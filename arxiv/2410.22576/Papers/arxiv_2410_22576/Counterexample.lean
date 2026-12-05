module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoxi Liu, Mattia Magnabosco, Yicheng Xia,
   "On the existence of $L^p$-Optimal Transport maps for norms on $\mathbb{R}^N$",
   arXiv:2410.22576 (v1), https://arxiv.org/abs/2410.22576v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22576.CylinderLike
public import Papers.arxiv_2410_22576.SecondaryVariational
public import Papers.arxiv_2410_22576.StrictConvexity

/-!
# Errata Counterexample to Unamended Theorem 5.1 and Corollary 5.2 ($1 < p < 2$)

This module constructs an explicit counterexample on $\mathbb{R}^2$ (`Euclid 2`) with exponent
$p = 3 / 2 \in (1, 2)$ and the cylinder-like $\ell^\infty$ norm
$\|(x_0, x_1)\|_\infty = \max(|x_0|, |x_1|)$ for `arXiv:2410.22576v1` (`main.tex`), demonstrating
that the conclusions of Theorem 5.1 and Corollary 5.2 fail when the secondary variational problem
$$\min_{\pi \in \Pi_1(\mu, \nu)} \int_{\mathbb{R}^N \times \mathbb{R}^N} d_{eu}^2(x, y) \,
  \mathrm{d}\pi(x, y)$$
has infinite value.

## Main declarations

- **`lInfSeminormR2`**: the $\ell^\infty$ norm on $\mathbb{R}^2$, proved to be a cylinder-like norm
  (`isCylinderLikeNorm_lInfSeminormR2`).
- **`counterexampleMu` and `counterexampleNu`**: Borel probability measures on $\mathbb{R}^2$ with
  $\mu \ll \mathscr{L}^2$ and finite $p$-th moments for $p = 3 / 2$ (hence finite primary optimal
  transport cost $\mathscr{C}(\mu, \nu) < \infty$) such that every coupling
  $\pi \in \mathsf{Adm}(\mu, \nu)$ has the same primary cost and infinite secondary Euclidean cost
  $\int d_{eu}^2(x, y) \, \mathrm{d}\pi(x, y) = \infty$.
- **`secondaryOptimalPlans_counterexample_eq_admissiblePlans`**: consequently
  $\Pi_2(\mu, \nu) = \Pi_1(\mu, \nu) = \mathsf{Adm}(\mu, \nu)$, which contains both the independent
  product plan $\mu \otimes \nu$ (not induced by any transport map) and the deterministic graph plan
  $(\mathrm{id}, T)_\# \mu$.
- **`counterexample_corollary_5_2_rpow_three_halves`**,
  **`counterexample_theorem_5_1_infinite_secondary_cost`**, **`not_theorem_5_1_unamended`**, and
  **`not_corollary_5_2_unamended`**: constructive counterexample bundles and public disproof
  theorems under standard Lean axioms.

## Source correspondence

- **Section 5 (`main.tex` lines 582–585)**: refuted unamended
  statement of Theorem 5.1 (`not_theorem_5_1_unamended`).
- **Section 5 (`main.tex` lines 672–675)**: refuted
  unamended statement of Corollary 5.2 for $1 < p < 2$ (`not_corollary_5_2_unamended`).
- **Section 3 (`main.tex` line 359, Proposition 3.4(ii))**: `isCylinderLike_lInfSeminormR2`.

## Formalization Notes

- Unamended Theorem 5.1 and Corollary 5.2 ($1 < p < 2$) in `arXiv:2410.22576v1` omit finiteness of
  the secondary Euclidean cost on $\Pi_1(\mu, \nu)$; see `README.md#formalization-notes` and
  the sharp repairs in `Papers/arxiv_2410_22576/MainTheorem.lean`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2410_22576

/-! ### 1. The $\ell^\infty$ Cylinder-Like Norm on $\mathbb{R}^2$ -/

/-- The $\ell^\infty$ norm $\|(x_0, x_1)\|_\infty = \max(|x_0|, |x_1|)$ on $\mathbb{R}^2$ bundled
as a `Seminorm ℝ (Euclid 2)`. -/
def lInfSeminormR2 : Seminorm ℝ (Euclid 2) :=
  absInnerSeminorm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ⊔
    absInnerSeminorm (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

theorem lInfSeminormR2_def :
    lInfSeminormR2 =
      absInnerSeminorm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ⊔
        absInnerSeminorm (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by rfl

@[simp, grind =]
theorem lInfSeminormR2_apply (x : Euclid 2) :
    lInfSeminormR2 x = max |x.ofLp 0| |x.ofLp 1| := by
  simp [lInfSeminormR2_def, Seminorm.sup_apply, EuclideanSpace.inner_single_left]

/-- The $\ell^\infty$ seminorm on $\mathbb{R}^2$ is a norm ($p(x) = 0 \implies x = 0$). -/
theorem isNormSeminorm_lInfSeminormR2 : IsNormSeminorm lInfSeminormR2 := by
  rw [isNormSeminorm_iff]; intro x hx; rw [lInfSeminormR2_apply] at hx
  have hx0 : x.ofLp 0 = 0 :=
    abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hx.le) (abs_nonneg _))
  have hx1 : x.ofLp 1 = 0 :=
    abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hx.le) (abs_nonneg _))
  ext i; fin_cases i <;> assumption

/-- The $\ell^\infty$ norm on $\mathbb{R}^2$ is cylinder-like. -/
theorem isCylinderLike_lInfSeminormR2 :
    IsCylinderLike (fun x : Euclid 2 ↦ lInfSeminormR2 x) :=
  isCylinderLike_seminorm_fin_two isNormSeminorm_lInfSeminormR2

/-- The $\ell^\infty$ norm on $\mathbb{R}^2$ is a cylinder-like norm. -/
theorem isCylinderLikeNorm_lInfSeminormR2 : IsCylinderLikeNorm lInfSeminormR2 :=
  isCylinderLikeNorm_of_isNormSeminorm_fin_two isNormSeminorm_lInfSeminormR2

/-- When $x_0 \le -2$, $x_1 \in [0, 1]$, $y_0 = 0$, and $y_1 \in [0, 1]$, the horizontal separation
$|y_0 - x_0| = -x_0 \ge 2$ dominates the vertical separation $|y_1 - x_1| \le 1$, so
$\|y - x\|_\infty = -x_0$ depends only on $x$. -/
theorem lInfSeminormR2_sub_eq_neg_fst {x y : Euclid 2}
    (hx0 : x.ofLp 0 ≤ -2) (hx1 : x.ofLp 1 ∈ Icc (0 : ℝ) 1)
    (hy0 : y.ofLp 0 = 0) (hy1 : y.ofLp 1 ∈ Icc (0 : ℝ) 1) :
    lInfSeminormR2 (y - x) = -x.ofLp 0 := by
  rw [lInfSeminormR2_apply]
  have h0 : |(y - x).ofLp 0| = -x.ofLp 0 := by
    change |y.ofLp 0 - x.ofLp 0| = -x.ofLp 0
    rw [hy0, zero_sub, abs_neg, abs_of_nonpos (by linarith)]
  have h1 : |(y - x).ofLp 1| ≤ -x.ofLp 0 := by
    change |y.ofLp 1 - x.ofLp 1| ≤ -x.ofLp 0
    rw [abs_le]; constructor <;> linarith [hx1.1, hx1.2, hy1.1, hy1.2]
  rw [h0]; exact max_eq_left h1

/-- When $x_0 \le -2$ and $y_0 = 0$, $(-x_0)^2 \le d_{eu}(x, y)^2$. -/
theorem sq_neg_fst_le_dist_sq {x y : Euclid 2}
    (hx0 : x.ofLp 0 ≤ -2) (hy0 : y.ofLp 0 = 0) :
    (-x.ofLp 0) ^ 2 ≤ dist x y ^ 2 := by
  rw [dist_eq_norm]
  have hcoord : -x.ofLp 0 ≤ ‖x - y‖ := by
    have hle := PiLp.norm_apply_le (x - y) (0 : Fin 2)
    change |x.ofLp 0 - y.ofLp 0| ≤ ‖x - y‖ at hle
    rwa [hy0, sub_zero, abs_of_nonpos (by linarith)] at hle
  exact pow_le_pow_left₀ (by linarith) hcoord 2

/-! ### 2. The Sequence of Balls $B_n$ and Probability Measure $\mu$ -/

/-- Center $c_n = (-(4^n + 2), 1 / 2) \in \mathbb{R}^2$ of the $n$-th ball in the construction of
$\mu$. -/
def counterexampleCenter (n : ℕ) : Euclid 2 :=
  WithLp.toLp 2 ![-((4 : ℝ) ^ n + 2), 1 / 2]

/-- The $n$-th open ball $B_n = B_{1/4}(c_n) \subseteq \mathbb{R}^2$. -/
def counterexampleBall (n : ℕ) : Set (Euclid 2) :=
  Metric.ball (counterexampleCenter n) (1 / 4)

@[simp]
theorem measurableSet_counterexampleBall (n : ℕ) : MeasurableSet (counterexampleBall n) :=
  measurableSet_ball

/-- The region $S_\mu = \{x \in \mathbb{R}^2 \colon x_0 \le -2 \wedge x_1 \in [0, 1]\}$ containing
all balls $B_n$. -/
def counterexampleSupportMu : Set (Euclid 2) :=
  {x : Euclid 2 | x.ofLp 0 ≤ -2 ∧ x.ofLp 1 ∈ Icc (0 : ℝ) 1}

/-- The support region $S_\mu$ is Borel measurable. -/
theorem measurableSet_counterexampleSupportMu : MeasurableSet counterexampleSupportMu :=
  (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const).measurableSet.inter
    (isClosed_Icc.measurableSet.preimage (PiLp.continuous_apply 2 _ 1).measurable)

/-- Coordinate and norm bounds for points in $B_n$. -/
theorem mem_counterexampleBall_bounds {n : ℕ} {x : Euclid 2}
    (hx : x ∈ counterexampleBall n) :
    -(4 : ℝ) ^ n - 9 / 4 < x.ofLp 0 ∧ x.ofLp 0 < -(4 : ℝ) ^ n - 7 / 4 ∧
      x.ofLp 1 ∈ Icc (0 : ℝ) 1 ∧ (4 : ℝ) ^ n ≤ -x.ofLp 0 ∧ ‖x‖ ≤ (4 : ℝ) ^ (n + 1) := by
  have hball : ‖x - counterexampleCenter n‖ < 1 / 4 := by
    simpa [counterexampleBall, Metric.mem_ball, dist_eq_norm] using hx
  have h0_abs : |x.ofLp 0 - (-((4 : ℝ) ^ n + 2))| < 1 / 4 :=
    (PiLp.norm_apply_le (x - counterexampleCenter n) (0 : Fin 2)).trans_lt hball
  have h1_abs : |x.ofLp 1 - 1 / 2| < 1 / 4 :=
    (PiLp.norm_apply_le (x - counterexampleCenter n) (1 : Fin 2)).trans_lt hball
  have h0_lt := abs_lt.mp h0_abs
  have h1_lt := abs_lt.mp h1_abs
  have h4n_ge_one : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hx0_lo : -(4 : ℝ) ^ n - 9 / 4 < x.ofLp 0 := by linarith [h0_lt.1]
  have hx0_hi : x.ofLp 0 < -(4 : ℝ) ^ n - 7 / 4 := by linarith [h0_lt.2]
  have hx1_mem : x.ofLp 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h1_lt.1], by linarith [h1_lt.2]⟩
  have hnorm : ‖x‖ ≤ (4 : ℝ) ^ (n + 1) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsq : ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 ≤ ((4 : ℝ) ^ (n + 1)) ^ 2 := by
      simp only [Real.norm_eq_abs, sq_abs]
      have hx0_bound : -x.ofLp 0 ≤ (13 / 4 : ℝ) * (4 : ℝ) ^ n := by linarith
      have hx0_pos : 0 ≤ -x.ofLp 0 := by linarith
      have hx1_bound : x.ofLp 1 ≤ (4 : ℝ) ^ n := by linarith [hx1_mem.2]
      have hsq0 : x.ofLp 0 ^ 2 ≤ ((13 / 4 : ℝ) * (4 : ℝ) ^ n) ^ 2 := by nlinarith
      have hsq1 : x.ofLp 1 ^ 2 ≤ ((4 : ℝ) ^ n) ^ 2 := by nlinarith [hx1_mem.1]
      calc x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2
          ≤ ((13 / 4 : ℝ) * (4 : ℝ) ^ n) ^ 2 + ((4 : ℝ) ^ n) ^ 2 := add_le_add hsq0 hsq1
        _ = (185 / 16 : ℝ) * ((4 : ℝ) ^ n) ^ 2 := by ring
        _ ≤ (16 : ℝ) * ((4 : ℝ) ^ n) ^ 2 :=
            mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
        _ = ((4 : ℝ) ^ (n + 1)) ^ 2 := by rw [pow_succ']; ring
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  exact ⟨hx0_lo, hx0_hi, hx1_mem, by linarith, hnorm⟩

/-- Each ball $B_n$ lies inside the support region $S_\mu$. -/
theorem counterexampleBall_subset_supportMu (n : ℕ) :
    counterexampleBall n ⊆ counterexampleSupportMu := by
  intro x hx
  obtain ⟨_, hx0_hi, hx1, _, _⟩ := mem_counterexampleBall_bounds hx
  have h4n : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  exact ⟨by linarith, hx1⟩

/-- The ball $B_1$ is disjoint from $B_0$. -/
theorem counterexampleBall_one_subset_compl_zero :
    counterexampleBall 1 ⊆ (counterexampleBall 0)ᶜ := by
  intro x hx1 hx0
  have h1 := (mem_counterexampleBall_bounds hx1).2.1
  have h0 := (mem_counterexampleBall_bounds hx0).1
  norm_num at h1 h0; linarith

/-- Normalized Lebesgue probability measure on $B_n$. -/
def counterexampleBallMeasure (n : ℕ) : Measure (Euclid 2) :=
  (volume (counterexampleBall n))⁻¹ • volume.restrict (counterexampleBall n)

private lemma volume_counterexampleBall_ne_zero (n : ℕ) :
    volume (counterexampleBall n) ≠ 0 :=
  (Metric.measure_ball_pos volume (counterexampleCenter n) (by norm_num)).ne'

private lemma volume_counterexampleBall_ne_top (n : ℕ) :
    volume (counterexampleBall n) ≠ ∞ :=
  measure_ball_lt_top.ne

/-- The normalized Lebesgue restriction to $B_n$ is a probability measure. -/
instance instIsProbabilityMeasureCounterexampleBallMeasure (n : ℕ) :
    IsProbabilityMeasure (counterexampleBallMeasure n) :=
  ⟨by simp [counterexampleBallMeasure, Measure.restrict_apply MeasurableSet.univ,
      ENNReal.inv_mul_cancel (volume_counterexampleBall_ne_zero n)
        (volume_counterexampleBall_ne_top n)]⟩

/-- Each ball measure is absolutely continuous with respect to 2D Lebesgue measure. -/
theorem counterexampleBallMeasure_absolutelyContinuous (n : ℕ) :
    counterexampleBallMeasure n ≪ (volume : Measure (Euclid 2)) :=
  (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _

/-- The ball measure assigns full mass $1$ to $B_n$. -/
theorem counterexampleBallMeasure_self (n : ℕ) :
    counterexampleBallMeasure n (counterexampleBall n) = 1 := by
  simp [counterexampleBallMeasure,
    ENNReal.inv_mul_cancel (volume_counterexampleBall_ne_zero n)
      (volume_counterexampleBall_ne_top n)]

/-- The ball measure assigns zero mass to $B_n^c$. -/
theorem counterexampleBallMeasure_compl (n : ℕ) :
    counterexampleBallMeasure n (counterexampleBall n)ᶜ = 0 := by
  simp [counterexampleBallMeasure]

/-- Normalization constant $Z = \sum_{n=0}^\infty (1 / 9)^n \in (0, \infty)$. -/
def counterexampleNormConst : ℝ≥0∞ :=
  ∑' n : ℕ, (1 / 9 : ℝ≥0∞) ^ n

/-- The normalization constant $Z$ is non-zero. -/
theorem counterexampleNormConst_ne_zero : counterexampleNormConst ≠ 0 := by
  rw [counterexampleNormConst, ne_eq, tsum_eq_zero_iff]; intro h; simpa using h 0

/-- The normalization constant $Z$ is finite. -/
theorem counterexampleNormConst_ne_top : counterexampleNormConst ≠ ∞ := by
  rw [counterexampleNormConst, ENNReal.tsum_geometric, ENNReal.inv_ne_top]
  have hle : (1 / 9 : ℝ≥0∞) < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]; norm_num
  exact (tsub_pos_of_lt hle).ne'

/-- The source probability measure
$\mu = Z^{-1} \sum_{n=0}^\infty 9^{-n} \mu_{B_n} \in \mathscr{P}(\mathbb{R}^2)$. -/
def counterexampleMu : Measure (Euclid 2) :=
  counterexampleNormConst⁻¹ •
    Measure.sum (fun n : ℕ ↦ (1 / 9 : ℝ≥0∞) ^ n • counterexampleBallMeasure n)

/-- The source measure $\mu$ is a probability measure on $\mathbb{R}^2$. -/
instance instIsProbabilityMeasureCounterexampleMu :
    IsProbabilityMeasure counterexampleMu := by
  refine ⟨?_⟩
  rw [counterexampleMu, smul_apply, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel counterexampleNormConst_ne_zero counterexampleNormConst_ne_top

/-- The source measure $\mu$ is absolutely continuous with respect to 2D Lebesgue measure. -/
theorem counterexampleMu_absolutelyContinuous :
    counterexampleMu ≪ (volume : Measure (Euclid 2)) := by
  refine (Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_).smul_left _
  rw [Measure.sum_apply _ hs, tsum_eq_zero_iff]
  exact fun n ↦ by simp [(counterexampleBallMeasure_absolutelyContinuous n) hvol]

/-- The complement of $S_\mu$ has zero $\mu$-measure. -/
theorem counterexampleMu_compl_supportMu :
    counterexampleMu counterexampleSupportMuᶜ = 0 := by
  rw [counterexampleMu, smul_apply,
    Measure.sum_apply _ measurableSet_counterexampleSupportMu.compl, smul_eq_mul]
  have hzero (n : ℕ) : counterexampleBallMeasure n counterexampleSupportMuᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr (counterexampleBall_subset_supportMu n))
      (counterexampleBallMeasure_compl n)
  simp [hzero]

/-- The ball $B_0$ has positive $\mu$-measure. -/
theorem counterexampleMu_ball_zero_pos :
    0 < counterexampleMu (counterexampleBall 0) := by
  rw [counterexampleMu, smul_apply,
    Measure.sum_apply _ (measurableSet_counterexampleBall 0), smul_eq_mul]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr counterexampleNormConst_ne_top) ?_
  have h0 := le_tsum
    (fun n : ℕ ↦ ((1 / 9 : ℝ≥0∞) ^ n • counterexampleBallMeasure n) (counterexampleBall 0)) 0
  have hle : (1 : ℝ≥0∞) ≤
      ∑' n : ℕ, ((1 / 9 : ℝ≥0∞) ^ n • counterexampleBallMeasure n) (counterexampleBall 0) := by
    simpa [counterexampleBallMeasure_self 0] using h0
  exact ne_of_gt (zero_lt_one.trans_le hle)

/-- The complement of $B_0$ has positive $\mu$-measure (witnessed by $B_1 \subseteq B_0^c$). -/
theorem counterexampleMu_compl_ball_zero_pos :
    0 < counterexampleMu (counterexampleBall 0)ᶜ := by
  refine lt_of_lt_of_le ?_ (measure_mono counterexampleBall_one_subset_compl_zero)
  rw [counterexampleMu, smul_apply,
    Measure.sum_apply _ (measurableSet_counterexampleBall 1), smul_eq_mul]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr counterexampleNormConst_ne_top) ?_
  have h1 := le_tsum
    (fun n : ℕ ↦ ((1 / 9 : ℝ≥0∞) ^ n • counterexampleBallMeasure n) (counterexampleBall 1)) 1
  have hle : (1 / 9 : ℝ≥0∞) ≤
      ∑' n : ℕ, ((1 / 9 : ℝ≥0∞) ^ n • counterexampleBallMeasure n) (counterexampleBall 1) := by
    simpa [counterexampleBallMeasure_self 1] using h1
  exact ne_of_gt ((ENNReal.div_pos one_ne_zero (by norm_num)).trans_le hle)

private lemma four_pow_rpow_three_halves (k : ℕ) :
    ((4 : ℝ) ^ k) ^ (3 / 2 : ℝ) = (8 : ℝ) ^ k := by
  have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    have h42 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h42, ← Real.rpow_mul (by norm_num)]; norm_num
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num), ih, h4, pow_succ]

/-- The probability measure $\mu$ has finite $p$-th moment for $p = 3 / 2$. -/
theorem hasFiniteMoment_counterexampleMu :
    TauCeti.HasFiniteMoment (ENNReal.ofReal (3 / 2)) counterexampleMu := by
  have hp0 : ENNReal.ofReal (3 / 2) ≠ 0 := by simp
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 ENNReal.ofReal_ne_top
    (0 : Euclid 2) counterexampleMu, ENNReal.toReal_ofReal (by norm_num), counterexampleMu,
    lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul]
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr counterexampleNormConst_ne_zero) ?_
  have hterm (n : ℕ) :
      ∫⁻ y, edist (0 : Euclid 2) y ^ (3 / 2 : ℝ)
        ∂((1 / 9 : ℝ≥0∞) ^ n • counterexampleBallMeasure n) ≤ 8 * (8 / 9 : ℝ≥0∞) ^ n := by
    rw [lintegral_smul_measure, smul_eq_mul]
    have hball_bound :
        ∫⁻ y, edist (0 : Euclid 2) y ^ (3 / 2 : ℝ) ∂(counterexampleBallMeasure n) ≤
          8 * (8 : ℝ≥0∞) ^ n := by
      have hae : ∀ᵐ y ∂(counterexampleBallMeasure n), y ∈ counterexampleBall n :=
        ae_iff.mpr (counterexampleBallMeasure_compl n)
      calc ∫⁻ y, edist (0 : Euclid 2) y ^ (3 / 2 : ℝ) ∂(counterexampleBallMeasure n)
          ≤ ∫⁻ _, (8 * (8 : ℝ≥0∞) ^ n) ∂(counterexampleBallMeasure n) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae] with y hy
            have hy_norm := (mem_counterexampleBall_bounds hy).2.2.2.2
            rw [edist_dist, dist_zero_left,
              ENNReal.ofReal_rpow_of_nonneg (norm_nonneg y) (by norm_num)]
            have hrpow : ‖y‖ ^ (3 / 2 : ℝ) ≤ (8 : ℝ) ^ (n + 1) :=
              (Real.rpow_le_rpow (norm_nonneg y) hy_norm (by norm_num)).trans_eq
                (four_pow_rpow_three_halves (n + 1))
            calc ENNReal.ofReal (‖y‖ ^ (3 / 2 : ℝ))
                ≤ ENNReal.ofReal ((8 : ℝ) ^ (n + 1)) := ENNReal.ofReal_le_ofReal hrpow
              _ = 8 * (8 : ℝ≥0∞) ^ n := by
                rw [pow_succ', ENNReal.ofReal_mul (by norm_num),
                  ENNReal.ofReal_pow (by norm_num)]; norm_num
        _ = 8 * (8 : ℝ≥0∞) ^ n := by simp
    have h89 : (1 / 9 : ℝ≥0∞) * 8 = 8 / 9 := by
      rw [div_eq_mul_inv, one_mul, mul_comm, ← div_eq_mul_inv]
    calc (1 / 9 : ℝ≥0∞) ^ n *
          ∫⁻ y, edist (0 : Euclid 2) y ^ (3 / 2 : ℝ) ∂(counterexampleBallMeasure n)
        ≤ (1 / 9 : ℝ≥0∞) ^ n * (8 * (8 : ℝ≥0∞) ^ n) := mul_le_mul_right hball_bound _
      _ = 8 * ((1 / 9 : ℝ≥0∞) ^ n * (8 : ℝ≥0∞) ^ n) := by ring
      _ = 8 * (8 / 9 : ℝ≥0∞) ^ n := by rw [← mul_pow, h89]
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hterm)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hlt : (8 / 9 : ℝ≥0∞) < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]; norm_num
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hlt).ne')

/-- Under $\mu$, the second moment of the first coordinate is infinite:
$\int (-x_0)^2 \, \mathrm{d}\mu(x) = \infty$. -/
theorem lintegral_sq_neg_fst_counterexampleMu :
    ∫⁻ x, ENNReal.ofReal ((-x.ofLp 0) ^ 2) ∂counterexampleMu = ∞ := by
  rw [counterexampleMu, lintegral_smul_measure, lintegral_sum_measure, smul_eq_mul]
  refine ENNReal.mul_eq_top.mpr
    (Or.inl ⟨ENNReal.inv_ne_zero.mpr counterexampleNormConst_ne_top, ?_⟩)
  have hterm : (fun _ : ℕ ↦ (1 : ℝ≥0∞)) ≤
      fun n : ℕ ↦ ∫⁻ x, ENNReal.ofReal ((-x.ofLp 0) ^ 2)
        ∂((1 / 9 : ℝ≥0∞) ^ n • counterexampleBallMeasure n) := by
    intro n; dsimp only; rw [lintegral_smul_measure, smul_eq_mul]
    have hae : ∀ᵐ x ∂(counterexampleBallMeasure n), x ∈ counterexampleBall n :=
      ae_iff.mpr (counterexampleBallMeasure_compl n)
    have hball_ge :
        (16 : ℝ≥0∞) ^ n ≤
          ∫⁻ x, ENNReal.ofReal ((-x.ofLp 0) ^ 2) ∂(counterexampleBallMeasure n) := by
      calc (16 : ℝ≥0∞) ^ n
          = ∫⁻ _, (16 : ℝ≥0∞) ^ n ∂(counterexampleBallMeasure n) := by simp
        _ ≤ ∫⁻ x, ENNReal.ofReal ((-x.ofLp 0) ^ 2) ∂(counterexampleBallMeasure n) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae] with x hx
            have hx0 := (mem_counterexampleBall_bounds hx).2.2.2.1
            have h16 : (16 : ℝ) ^ n = ((4 : ℝ) ^ n) ^ 2 := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            have hsq : (16 : ℝ) ^ n ≤ (-x.ofLp 0) ^ 2 :=
              h16 ▸ pow_le_pow_left₀ (by positivity) hx0 2
            calc (16 : ℝ≥0∞) ^ n
                = ENNReal.ofReal ((16 : ℝ) ^ n) := by
                  rw [ENNReal.ofReal_pow (by norm_num)]; norm_num
              _ ≤ ENNReal.ofReal ((-x.ofLp 0) ^ 2) := ENNReal.ofReal_le_ofReal hsq
    have h169 : (1 / 9 : ℝ≥0∞) * 16 = 16 / 9 := by
      rw [div_eq_mul_inv, one_mul, mul_comm, ← div_eq_mul_inv]
    calc (1 : ℝ≥0∞) = (1 : ℝ≥0∞) ^ n := (one_pow n).symm
      _ ≤ (16 / 9 : ℝ≥0∞) ^ n := by
          refine pow_le_pow_left' ?_ n
          rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)), one_mul]
          norm_num
      _ = (1 / 9 : ℝ≥0∞) ^ n * (16 : ℝ≥0∞) ^ n := by rw [← mul_pow, h169]
      _ ≤ (1 / 9 : ℝ≥0∞) ^ n *
            ∫⁻ x, ENNReal.ofReal ((-x.ofLp 0) ^ 2) ∂(counterexampleBallMeasure n) :=
          mul_le_mul_right hball_ge _
  exact top_unique
    (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) one_ne_zero ▸ tsum_le_tsum hterm)

/-! ### 3. The Target Probability Measure $\nu$ and Transport Map $T$ -/

/-- Upper target atom $y^+ = (0, 1 / 4) \in \mathbb{R}^2$. -/
def counterexampleYPlus : Euclid 2 := WithLp.toLp 2 ![0, 1 / 4]

/-- Lower target atom $y^- = (0, 3 / 4) \in \mathbb{R}^2$. -/
def counterexampleYMinus : Euclid 2 := WithLp.toLp 2 ![0, 3 / 4]

/-- The two target atoms $y^+ = (0, 1 / 4)$ and $y^- = (0, 3 / 4)$ are distinct. -/
theorem counterexampleYPlus_ne_YMinus : counterexampleYPlus ≠ counterexampleYMinus := by
  intro h
  have h1 : counterexampleYPlus.ofLp 1 = counterexampleYMinus.ofLp 1 := by rw [h]
  change (1 / 4 : ℝ) = 3 / 4 at h1; norm_num at h1

/-- The two-point support $S_\nu = \{y^+, y^-\}$ of $\nu$. -/
def counterexampleSupportNu : Set (Euclid 2) := {counterexampleYPlus, counterexampleYMinus}

/-- The two-point target support $S_\nu$ is Borel measurable. -/
theorem measurableSet_counterexampleSupportNu : MeasurableSet counterexampleSupportNu :=
  (MeasurableSet.singleton counterexampleYPlus).union
    (MeasurableSet.singleton counterexampleYMinus)

/-- The target probability measure
$\nu = \mu(B_0) \delta_{y^+} + \mu(B_0^c) \delta_{y^-} \in \mathscr{P}(\mathbb{R}^2)$. -/
def counterexampleNu : Measure (Euclid 2) :=
  counterexampleMu (counterexampleBall 0) • Measure.dirac counterexampleYPlus +
    counterexampleMu (counterexampleBall 0)ᶜ • Measure.dirac counterexampleYMinus

/-- The target measure $\nu$ is a probability measure on $\mathbb{R}^2$. -/
instance instIsProbabilityMeasureCounterexampleNu :
    IsProbabilityMeasure counterexampleNu := by
  refine ⟨?_⟩
  rw [counterexampleNu, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact (measure_add_measure_compl (measurableSet_counterexampleBall 0)).trans measure_univ

/-- The complement of $S_\nu$ has zero $\nu$-measure. -/
theorem counterexampleNu_compl_supportNu :
    counterexampleNu counterexampleSupportNuᶜ = 0 := by
  rw [counterexampleNu, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ measurableSet_counterexampleSupportNu.compl,
    Measure.dirac_apply' _ measurableSet_counterexampleSupportNu.compl]
  simp [counterexampleSupportNu]

/-- The $\nu$-measure of the singleton $\{y^+\}$ equals $\mu(B_0)$. -/
theorem counterexampleNu_singleton_YPlus :
    counterexampleNu {counterexampleYPlus} = counterexampleMu (counterexampleBall 0) := by
  simp [counterexampleNu, counterexampleYPlus_ne_YMinus.symm]

/-- The $\nu$-measure of the singleton $\{y^-\}$ equals $\mu(B_0^c)$. -/
theorem counterexampleNu_singleton_YMinus :
    counterexampleNu {counterexampleYMinus} = counterexampleMu (counterexampleBall 0)ᶜ := by
  simp [counterexampleNu, counterexampleYPlus_ne_YMinus]

/-- Since $\nu$ is supported on the finite set $\{y^+, y^-\}$, it has finite $p$-th moment for
$p = 3 / 2$. -/
theorem hasFiniteMoment_counterexampleNu :
    TauCeti.HasFiniteMoment (ENNReal.ofReal (3 / 2)) counterexampleNu := by
  refine TauCeti.hasFiniteMoment_of_ae_mem_finset
    (s := ({counterexampleYPlus, counterexampleYMinus} : Finset (Euclid 2)))
    counterexampleYPlus ?_
  rw [ae_iff]
  have hset : {y : Euclid 2 |
      y ∉ ({counterexampleYPlus, counterexampleYMinus} : Finset (Euclid 2))} =
      counterexampleSupportNuᶜ := by ext y; simp [counterexampleSupportNu]
  rw [hset]; exact counterexampleNu_compl_supportNu

/-- Deterministic transport map $T : \mathbb{R}^2 \to \mathbb{R}^2$ sending $B_0$ to $y^+$ and
$B_0^c$ to $y^-$. -/
def counterexampleMap (x : Euclid 2) : Euclid 2 :=
  by classical exact if x ∈ counterexampleBall 0 then counterexampleYPlus else counterexampleYMinus

/-- The deterministic counterexample transport map $T$ is Borel measurable. -/
theorem measurable_counterexampleMap : Measurable counterexampleMap := by
  classical
  exact Measurable.ite (measurableSet_counterexampleBall 0) measurable_const measurable_const

/-- The pushforward of $\mu$ under the deterministic counterexample map $T$ equals $\nu$. -/
theorem map_counterexampleMap_counterexampleMu :
    counterexampleMu.map counterexampleMap = counterexampleNu := by
  classical
  ext s hs
  rw [Measure.map_apply measurable_counterexampleMap hs, counterexampleNu,
    add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, smul_eq_mul, smul_eq_mul,
    ← measure_inter_add_sdiff (counterexampleMap ⁻¹' s) (measurableSet_counterexampleBall 0)]
  congr 1
  · by_cases hplus : counterexampleYPlus ∈ s
    · have hinter : counterexampleMap ⁻¹' s ∩ counterexampleBall 0 = counterexampleBall 0 := by
        ext x; simp only [mem_inter_iff, mem_preimage, counterexampleMap, and_iff_right_iff_imp]
        intro hx; split_ifs; exact hplus
      rw [hinter]; simp [hplus]
    · have hinter : counterexampleMap ⁻¹' s ∩ counterexampleBall 0 = ∅ := by
        ext x; simp only [mem_inter_iff, mem_preimage, counterexampleMap, mem_empty_iff_false,
          iff_false, not_and]
        intro hx hxs; split_ifs at hx; exact hplus hx
      rw [hinter]; simp [hplus]
  · by_cases hminus : counterexampleYMinus ∈ s
    · have hdiff : counterexampleMap ⁻¹' s \ counterexampleBall 0 = (counterexampleBall 0)ᶜ := by
        ext x; simp only [Set.mem_sdiff, mem_preimage, counterexampleMap, mem_compl_iff,
          and_iff_right_iff_imp]
        intro hx; split_ifs; exact hminus
      rw [hdiff]; simp [hminus]
    · have hdiff : counterexampleMap ⁻¹' s \ counterexampleBall 0 = ∅ := by
        ext x; simp only [Set.mem_sdiff, mem_preimage, counterexampleMap, mem_empty_iff_false,
          iff_false, not_and]
        intro hx hxs; split_ifs at hx; exact hminus hx
      rw [hdiff]; simp [hminus]

/-- The deterministic coupling $\pi_{\mathrm{map}} = (\mathrm{id}, T)_\# \mu$ of $\mu$ and $\nu$. -/
def counterexampleGraphPlan : Measure (Euclid 2 × Euclid 2) :=
  TauCeti.graphPlan counterexampleMap counterexampleMu

/-- The deterministic graph plan $\pi_{\mathrm{map}}$ is an admissible coupling of $\mu$ and
$\nu$. -/
theorem isCoupling_counterexampleGraphPlan :
    TauCeti.IsCoupling counterexampleGraphPlan counterexampleMu counterexampleNu :=
  (TauCeti.isCoupling_graphPlan_iff measurable_counterexampleMap.aemeasurable).mpr
    ⟨measurable_counterexampleMap.aemeasurable, map_counterexampleMap_counterexampleMu⟩

/-- The deterministic graph plan $\pi_{\mathrm{map}}$ is induced by a measurable map from $\mu$. -/
theorem isInducedByMap_counterexampleGraphPlan :
    IsInducedByMap counterexampleMu counterexampleGraphPlan :=
  isInducedByMap_iff.mpr ⟨counterexampleMap, measurable_counterexampleMap.aemeasurable, rfl⟩

/-! ### 4. Collapse of $\Pi_1(\mu, \nu)$ and $\Pi_2(\mu, \nu)$ to $\mathsf{Adm}(\mu, \nu)$ -/

/-- The primary cost function $c(x, y) = \|y - x\|_\infty^{3/2}$ on
$\mathbb{R}^2 \times \mathbb{R}^2$. -/
def counterexampleCost (z : Euclid 2 × Euclid 2) : ℝ≥0∞ :=
  ENNReal.ofReal (lInfSeminormR2 (z.2 - z.1) ^ (3 / 2 : ℝ))

theorem counterexampleCost_def (z : Euclid 2 × Euclid 2) :
    counterexampleCost z = ENNReal.ofReal (lInfSeminormR2 (z.2 - z.1) ^ (3 / 2 : ℝ)) := by rfl

/-- The optimal transport cost $\mathscr{C}(\mu, \nu)$ for the primary cost
$c(x, y) = \|y - x\|_\infty^{3/2}$ is finite. -/
theorem transportCost_counterexampleCost_ne_top :
    TauCeti.transportCost counterexampleCost counterexampleMu counterexampleNu ≠ ∞ :=
  transportCost_seminorm_rpow_ne_top_of_hasFiniteMoment lInfSeminormR2 (by norm_num)
    hasFiniteMoment_counterexampleMu hasFiniteMoment_counterexampleNu

/-- Every coupling $\pi \in \mathsf{Adm}(\mu, \nu)$ is concentrated on $S_\mu \times S_\nu$. -/
private lemma ae_mem_support_of_isCoupling {π : Measure (Euclid 2 × Euclid 2)}
    (hπ : TauCeti.IsCoupling π counterexampleMu counterexampleNu) :
    ∀ᵐ z ∂π, z.1 ∈ counterexampleSupportMu ∧ z.2 ∈ counterexampleSupportNu := by
  have h1 : π (counterexampleSupportMuᶜ ×ˢ univ) = 0 := by
    rw [hπ.measure_prod_univ measurableSet_counterexampleSupportMu.compl,
      counterexampleMu_compl_supportMu]
  have h2 : π (univ ×ˢ counterexampleSupportNuᶜ) = 0 := by
    rw [hπ.measure_univ_prod measurableSet_counterexampleSupportNu.compl,
      counterexampleNu_compl_supportNu]
  have hsub1 : {z : Euclid 2 × Euclid 2 | z.1 ∉ counterexampleSupportMu} ⊆
      counterexampleSupportMuᶜ ×ˢ univ := fun _ hz ↦ ⟨hz, trivial⟩
  have hsub2 : {z : Euclid 2 × Euclid 2 | z.2 ∉ counterexampleSupportNu} ⊆
      univ ×ˢ counterexampleSupportNuᶜ := fun _ hz ↦ ⟨trivial, hz⟩
  filter_upwards [ae_iff.mpr (measure_mono_null hsub1 h1),
    ae_iff.mpr (measure_mono_null hsub2 h2)] with z hz1 hz2 using ⟨hz1, hz2⟩

/-- Every coupling $\pi \in \mathsf{Adm}(\mu, \nu)$ has the same primary transport cost
$\int c \, \mathrm{d}\pi = \int (-x_0)^{3/2} \, \mathrm{d}\mu(x)$. -/
theorem lintegral_counterexampleCost_eq_of_isCoupling {π : Measure (Euclid 2 × Euclid 2)}
    (hπ : TauCeti.IsCoupling π counterexampleMu counterexampleNu) :
    ∫⁻ z, counterexampleCost z ∂π =
      ∫⁻ x, ENNReal.ofReal ((-x.ofLp 0) ^ (3 / 2 : ℝ)) ∂counterexampleMu := by
  have hae : counterexampleCost =ᵐ[π]
      fun z : Euclid 2 × Euclid 2 ↦ ENNReal.ofReal ((-z.1.ofLp 0) ^ (3 / 2 : ℝ)) := by
    filter_upwards [ae_mem_support_of_isCoupling hπ] with z ⟨hz1, hz2⟩
    have hy : z.2.ofLp 0 = 0 ∧ z.2.ofLp 1 ∈ Icc (0 : ℝ) 1 := by
      rcases hz2 with hz2 | hz2 <;> rw [hz2]
      · exact ⟨rfl, show (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩⟩
      · exact ⟨rfl, show (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨by norm_num, by norm_num⟩⟩
    simp only [counterexampleCost_def, lInfSeminormR2_sub_eq_neg_fst hz1.1 hz1.2 hy.1 hy.2]
  have hm : Measurable (fun x : Euclid 2 ↦ ENNReal.ofReal ((-x.ofLp 0) ^ (3 / 2 : ℝ))) :=
    (ENNReal.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 _ 0).neg.rpow_const fun _ ↦ Or.inr (by norm_num))).measurable
  rw [lintegral_congr_ae hae, hπ.lintegral_comp_fst hm.aemeasurable]

/-- Since every admissible coupling has the same primary cost, every admissible coupling is primary
optimal: $\Pi_1(\mu, \nu) = \mathsf{Adm}(\mu, \nu)$. -/
theorem optimalPlans_counterexample_eq_admissiblePlans :
    optimalPlans counterexampleCost counterexampleMu counterexampleNu =
      admissiblePlans counterexampleMu counterexampleNu := by
  refine Subset.antisymm (optimalPlans_subset_admissiblePlans _ _ _) (fun π hπ ↦ ?_)
  rw [mem_admissiblePlans_iff] at hπ
  rw [mem_optimalPlans_iff, TauCeti.isOptimalCoupling_iff]
  refine ⟨hπ, fun σ hσ ↦ ?_⟩
  rw [lintegral_counterexampleCost_eq_of_isCoupling hπ,
    lintegral_counterexampleCost_eq_of_isCoupling hσ]

/-- Every coupling $\pi \in \mathsf{Adm}(\mu, \nu)$ has infinite secondary Euclidean cost:
$\int d_{eu}^2(x, y) \, \mathrm{d}\pi(x, y) = \infty$. -/
theorem lintegral_euclideanSqCost_eq_top_of_isCoupling {π : Measure (Euclid 2 × Euclid 2)}
    (hπ : TauCeti.IsCoupling π counterexampleMu counterexampleNu) :
    ∫⁻ z, euclideanSqCost z ∂π = ∞ := by
  have hle :
      (fun z : Euclid 2 × Euclid 2 ↦ ENNReal.ofReal ((-z.1.ofLp 0) ^ 2)) ≤ᵐ[π]
        euclideanSqCost := by
    filter_upwards [ae_mem_support_of_isCoupling hπ] with z ⟨hz1, hz2⟩
    have hy0 : z.2.ofLp 0 = 0 := by rcases hz2 with hz2 | hz2 <;> rw [hz2] <;> rfl
    rw [euclideanSqCost_def]; exact ENNReal.ofReal_le_ofReal (sq_neg_fst_le_dist_sq hz1.1 hy0)
  have hm : Measurable (fun x : Euclid 2 ↦ ENNReal.ofReal ((-x.ofLp 0) ^ 2)) :=
    (ENNReal.continuous_ofReal.comp (((PiLp.continuous_apply 2 _ 0).neg).pow 2)).measurable
  have hfst : ∫⁻ z, ENNReal.ofReal ((-z.1.ofLp 0) ^ 2) ∂π = ∞ := by
    rw [hπ.lintegral_comp_fst hm.aemeasurable, lintegral_sq_neg_fst_counterexampleMu]
  exact top_unique (hfst ▸ lintegral_mono_ae hle)

/-- Because $\Pi_1(\mu, \nu) = \mathsf{Adm}(\mu, \nu)$ and every plan has secondary cost $\infty$,
the secondary optimal plan set collapses to all admissible plans:
$\Pi_2(\mu, \nu) = \mathsf{Adm}(\mu, \nu)$. -/
theorem secondaryOptimalPlans_counterexample_eq_admissiblePlans :
    secondaryOptimalPlans counterexampleCost counterexampleMu counterexampleNu =
      admissiblePlans counterexampleMu counterexampleNu := by
  ext π
  rw [mem_secondaryOptimalPlans_iff, optimalPlans_counterexample_eq_admissiblePlans]
  refine ⟨fun h ↦ h.1, fun hπ ↦ ⟨hπ, fun σ hσ ↦ ?_⟩⟩
  rw [lintegral_euclideanSqCost_eq_top_of_isCoupling (mem_admissiblePlans_iff.mp hσ)]
  exact le_top

/-! ### 5. Failure of Map-Inducibility and Uniqueness in $\Pi_2(\mu, \nu)$ -/

/-- The independent product coupling $\mu \otimes \nu$ is not induced by any measurable map from
$\mu$. -/
theorem not_isInducedByMap_counterexampleMu_prod_counterexampleNu :
    ¬ IsInducedByMap counterexampleMu (counterexampleMu.prod counterexampleNu) := by
  intro hind
  rcases isInducedByMap_iff.mp hind with ⟨T₀, hT₀, hprod₀⟩
  let T : Euclid 2 → Euclid 2 := hT₀.mk T₀
  have hTm : Measurable T := hT₀.measurable_mk
  have hprod : counterexampleMu.prod counterexampleNu = TauCeti.graphPlan T counterexampleMu :=
    hprod₀.trans (TauCeti.graphPlan_congr hT₀.ae_eq_mk)
  let E : Set (Euclid 2) := T ⁻¹' {counterexampleYPlus}
  have hEm : MeasurableSet E := hTm (MeasurableSet.singleton counterexampleYPlus)
  have hrect_minus :
      (counterexampleMu.prod counterexampleNu) (E ×ˢ {counterexampleYMinus}) = 0 := by
    rw [hprod, TauCeti.graphPlan_def,
      Measure.map_apply (measurable_id'.prodMk hTm)
        (hEm.prod (MeasurableSet.singleton counterexampleYMinus))]
    have hempty : (fun x ↦ (x, T x)) ⁻¹' (E ×ˢ {counterexampleYMinus}) = ∅ := by
      ext x; simp only [mem_preimage, mem_prod, mem_singleton_iff, mem_empty_iff_false, iff_false,
        not_and, E]
      exact fun hxplus hxminus ↦ counterexampleYPlus_ne_YMinus (hxplus.symm.trans hxminus)
    simp [hempty]
  have hrect_plus :
      (counterexampleMu.prod counterexampleNu) (Eᶜ ×ˢ {counterexampleYPlus}) = 0 := by
    rw [hprod, TauCeti.graphPlan_def,
      Measure.map_apply (measurable_id'.prodMk hTm)
        (hEm.compl.prod (MeasurableSet.singleton counterexampleYPlus))]
    have hempty : (fun x ↦ (x, T x)) ⁻¹' (Eᶜ ×ˢ {counterexampleYPlus}) = ∅ := by
      ext x; simp only [mem_preimage, mem_prod, mem_compl_iff, mem_singleton_iff,
        mem_empty_iff_false, iff_false, not_and, E]
      exact fun hnot hxplus ↦ hnot hxplus
    simp [hempty]
  rw [Measure.prod_prod, counterexampleNu_singleton_YMinus, mul_eq_zero] at hrect_minus
  rw [Measure.prod_prod, counterexampleNu_singleton_YPlus, mul_eq_zero] at hrect_plus
  have hE0 : counterexampleMu E = 0 :=
    hrect_minus.resolve_right counterexampleMu_compl_ball_zero_pos.ne'
  have hEc0 : counterexampleMu Eᶜ = 0 :=
    hrect_plus.resolve_right counterexampleMu_ball_zero_pos.ne'
  have huniv : counterexampleMu univ = 0 := by
    rw [← measure_add_measure_compl hEm, hE0, hEc0, add_zero]
  exact one_ne_zero (measure_univ.symm.trans huniv)

/-- The independent product plan $\mu \otimes \nu$ belongs to $\Pi_2(\mu, \nu)$ in the
counterexample. -/
theorem prod_mem_secondaryOptimalPlans_counterexample :
    counterexampleMu.prod counterexampleNu ∈
      secondaryOptimalPlans counterexampleCost counterexampleMu counterexampleNu := by
  rw [secondaryOptimalPlans_counterexample_eq_admissiblePlans, mem_admissiblePlans_iff]
  exact TauCeti.isCoupling_prod counterexampleMu counterexampleNu

/-- The deterministic graph plan $(\mathrm{id}, T)_\# \mu$ belongs to $\Pi_2(\mu, \nu)$ in the
counterexample. -/
theorem graphPlan_mem_secondaryOptimalPlans_counterexample :
    counterexampleGraphPlan ∈
      secondaryOptimalPlans counterexampleCost counterexampleMu counterexampleNu := by
  rw [secondaryOptimalPlans_counterexample_eq_admissiblePlans, mem_admissiblePlans_iff]
  exact isCoupling_counterexampleGraphPlan

/-- The secondary optimal plan set $\Pi_2(\mu, \nu)$ in the counterexample has no unique
element. -/
theorem not_existsUnique_secondaryOptimalPlans_counterexample :
    ¬ ∃! π, π ∈ secondaryOptimalPlans counterexampleCost counterexampleMu counterexampleNu := by
  rintro ⟨π, _, huniq⟩
  have h1 : counterexampleMu.prod counterexampleNu = π :=
    huniq _ prod_mem_secondaryOptimalPlans_counterexample
  have h2 : counterexampleGraphPlan = π :=
    huniq _ graphPlan_mem_secondaryOptimalPlans_counterexample
  exact not_isInducedByMap_counterexampleMu_prod_counterexampleNu
    ((h1.trans h2.symm).symm ▸ isInducedByMap_counterexampleGraphPlan)

/-! ### 6. Headline Errata Counterexample Theorems -/

/-- Counterexample for $p$-th power cylinder-like norm costs with $1 < p < 2$ and infinite second
moments: on $\mathbb{R}^2$ (`Euclid 2`) with the cylinder-like $\ell^\infty$ norm $p_{\mathrm{norm}}
= \|\cdot\|_\infty$ and exponent $p = 3 / 2 \in (1, 2)$, the Borel probability measures
$\mu = \mathtt{counterexampleMu}$ and $\nu = \mathtt{counterexampleNu}$ satisfy $\mu \ll
\mathscr{L}^2$ and have finite $p$-th order moments (and finite primary optimal transport cost
$\mathscr{C}(\mu, \nu) < \infty$), yet $\Pi_2(\mu, \nu)$ neither has a unique element nor consists
solely of plans induced by a transport map. -/
theorem counterexample_corollary_5_2_rpow_three_halves :
    IsCylinderLikeNorm lInfSeminormR2 ∧
      ((1 : ℝ) < 3 / 2 ∧ (3 / 2 : ℝ) < 2) ∧
      IsProbabilityMeasure counterexampleMu ∧
      IsProbabilityMeasure counterexampleNu ∧
      counterexampleMu ≪ (volume : Measure (Euclid 2)) ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal (3 / 2)) counterexampleMu ∧
      TauCeti.HasFiniteMoment (ENNReal.ofReal (3 / 2)) counterexampleNu ∧
      TauCeti.transportCost counterexampleCost counterexampleMu counterexampleNu ≠ ∞ ∧
      (¬ ∃! π, π ∈ secondaryOptimalPlans counterexampleCost counterexampleMu counterexampleNu) ∧
      (∃ π ∈ secondaryOptimalPlans counterexampleCost counterexampleMu counterexampleNu,
        ¬ IsInducedByMap counterexampleMu π) :=
  ⟨isCylinderLikeNorm_lInfSeminormR2, ⟨by norm_num, by norm_num⟩,
    instIsProbabilityMeasureCounterexampleMu, instIsProbabilityMeasureCounterexampleNu,
    counterexampleMu_absolutelyContinuous, hasFiniteMoment_counterexampleMu,
    hasFiniteMoment_counterexampleNu, transportCost_counterexampleCost_ne_top,
    not_existsUnique_secondaryOptimalPlans_counterexample,
    ⟨counterexampleMu.prod counterexampleNu, prod_mem_secondaryOptimalPlans_counterexample,
      not_isInducedByMap_counterexampleMu_prod_counterexampleNu⟩⟩

/-- Counterexample for cylinder-like costs without a finite secondary Euclidean cost hypothesis:
on $\mathbb{R}^2$ (`Euclid 2`), the strictly convex increasing function $f(t) = t^{3/2}$ on
$[0, \infty)$ and the cylinder-like convex function $g(x) = \|x\|_\infty$ together with the
probability measures $\mu = \mathtt{counterexampleMu} \ll \mathscr{L}^2$ and
$\nu = \mathtt{counterexampleNu}$ have finite primary optimal cost $\mathscr{C}(\mu, \nu) < \infty$,
while every plan in $\Pi_1(\mu, \nu)$ has infinite secondary cost
$\int d_{eu}^2(x, y) \, \mathrm{d}\pi(x, y) = \infty$ and $\Pi_2(\mu, \nu)$ fails both uniqueness
and map-inducibility. -/
theorem counterexample_theorem_5_1_infinite_secondary_cost :
    let f : ℝ → ℝ := fun t ↦ t ^ (3 / 2 : ℝ)
    let g : Euclid 2 → ℝ := fun x ↦ lInfSeminormR2 x
    let c : Euclid 2 × Euclid 2 → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (f (g (z.2 - z.1)))
    (∀ t ≥ 0, 0 ≤ f t) ∧ StrictMonoOn f (Ici 0) ∧ MonotoneOn f (Ici 0) ∧
      StrictConvexOn ℝ (Ici 0) f ∧ IsCylinderLike g ∧ IsProbabilityMeasure counterexampleMu ∧
      IsProbabilityMeasure counterexampleNu ∧
      counterexampleMu ≪ (volume : Measure (Euclid 2)) ∧
      TauCeti.transportCost c counterexampleMu counterexampleNu ≠ ∞ ∧
      (∀ π ∈ optimalPlans c counterexampleMu counterexampleNu,
        ∫⁻ z, euclideanSqCost z ∂π = ∞) ∧
      (¬ ∃! π, π ∈ secondaryOptimalPlans c counterexampleMu counterexampleNu) ∧
      (∃ π ∈ secondaryOptimalPlans c counterexampleMu counterexampleNu,
        ¬ IsInducedByMap counterexampleMu π) :=
  ⟨fun t ht ↦ Real.rpow_nonneg ht (3 / 2 : ℝ),
    fun _ ha _ _ hab ↦ Real.rpow_lt_rpow ha hab (by norm_num),
    fun _ ha _ _ hab ↦ Real.rpow_le_rpow ha hab (by norm_num),
    strictConvexOn_rpow (by norm_num), isCylinderLike_lInfSeminormR2,
    instIsProbabilityMeasureCounterexampleMu, instIsProbabilityMeasureCounterexampleNu,
    counterexampleMu_absolutelyContinuous, transportCost_counterexampleCost_ne_top,
    fun _ hπ ↦
      lintegral_euclideanSqCost_eq_top_of_isCoupling (mem_optimalPlans_iff.mp hπ).toIsCoupling,
    not_existsUnique_secondaryOptimalPlans_counterexample,
    ⟨counterexampleMu.prod counterexampleNu, prod_mem_secondaryOptimalPlans_counterexample,
      not_isInducedByMap_counterexampleMu_prod_counterexampleNu⟩⟩

/-- Disproof of the universal uniqueness and map-inducibility claim for cylinder-like costs
$c(x, y) = f(g(y - x))$ when finiteness of the secondary Euclidean cost is omitted, witnessed in
$\mathbb{R}^2$ by $f(t) = t^{3/2}$, $g = \|\cdot\|_\infty$, $\mu = \mathtt{counterexampleMu}$, and
$\nu = \mathtt{counterexampleNu}$. -/
theorem not_theorem_5_1_unamended :
    ¬ ∀ (N : ℕ) (f : ℝ → ℝ) (g : Euclid N → ℝ)
        (μ ν : Measure (Euclid N)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        (∀ t ≥ 0, 0 ≤ f t) → StrictMonoOn f (Ici 0) → StrictConvexOn ℝ (Ici 0) f →
        IsCylinderLike g → μ ≪ (volume : Measure (Euclid N)) →
        TauCeti.transportCost (fun z ↦ ENNReal.ofReal (f (g (z.2 - z.1)))) μ ν ≠ ∞ →
        let c := fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (f (g (z.2 - z.1)))
        (∃! π, π ∈ secondaryOptimalPlans c μ ν) ∧
          ∀ π ∈ secondaryOptimalPlans c μ ν, IsInducedByMap μ π := by
  intro h
  obtain ⟨hf_nn, hf_mono, _, hf_strict, hg, _, _, hμ, hfin, _, hnot_uniq, _⟩ :=
    counterexample_theorem_5_1_infinite_secondary_cost
  exact hnot_uniq (h 2 (fun t ↦ t ^ (3 / 2 : ℝ)) (fun x ↦ lInfSeminormR2 x)
    counterexampleMu counterexampleNu hf_nn hf_mono hf_strict hg hμ hfin).1

/-- Disproof of the universal uniqueness and map-inducibility claim for $p$-th power
cylinder-like norm costs $c(x, y) = \|y - x\|^p$ with $1 < p < \infty$ when finite second moments
or finite secondary Euclidean cost are omitted, witnessed in $\mathbb{R}^2$ by $\|\cdot\|_\infty$
and $p = 3 / 2$. -/
theorem not_corollary_5_2_unamended :
    ¬ ∀ (N : ℕ) (p_norm : Seminorm ℝ (Euclid N)) (p : ℝ)
        (μ ν : Measure (Euclid N)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
        IsCylinderLikeNorm p_norm → 1 < p →
        TauCeti.HasFiniteMoment (ENNReal.ofReal p) μ →
        TauCeti.HasFiniteMoment (ENNReal.ofReal p) ν →
        μ ≪ (volume : Measure (Euclid N)) →
        let c := fun z : Euclid N × Euclid N ↦ ENNReal.ofReal (p_norm (z.2 - z.1) ^ p)
        TauCeti.transportCost c μ ν ≠ ∞ ∧
          (∃! π, π ∈ secondaryOptimalPlans c μ ν) ∧
          ∀ π ∈ secondaryOptimalPlans c μ ν, IsInducedByMap μ π := by
  intro h
  obtain ⟨hp_norm, ⟨hp1, _⟩, _, _, hμ, hμm, hνm, _, hnot_uniq, _⟩ :=
    counterexample_corollary_5_2_rpow_three_halves
  exact hnot_uniq (h 2 lInfSeminormR2 (3 / 2) counterexampleMu counterexampleNu
    hp_norm hp1 hμm hνm hμ).2.1

end Papers.arxiv_2410_22576
