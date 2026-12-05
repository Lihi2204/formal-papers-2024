module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mai Oguchi, Mao Shinoda, "Hausdorff
   dimension of the parameters for $(\alpha,\beta)$-transformations with the specification
   property", arXiv:2403.14230 (v1), https://arxiv.org/abs/2403.14230. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.AffineCantorSet
public import Papers.arxiv_2403_14230.ParameterSeries
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Separation Gap Estimates, Polynomial Iterates, and Homogeneous IFS Dimension

This module formalizes the separation gap function $\Delta_N(x, y)$ and its uniform positive lower
bound on $[N - 1 - \alpha_N, N]$, the polynomial-like iterates $P_k(x)$ with Mean Value Theorem
Lipschitz bounds, and the exact Hausdorff dimension $\log(N - 2) / \log N$ of the homogeneous
one-dimensional iterated function system attractor $\Lambda_N$, all proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2403_14230.deltaGap`, `Papers.arxiv_2403_14230.gapConst`,
  `Papers.arxiv_2403_14230.exists_pos_deltaGap_ge_half`, and
  `Papers.arxiv_2403_14230.deltaGap_le_abs_sub_upperOrbitSeq`: separation gap $\Delta_N(x, y)$,
  continuity, positive uniform lower bound, and separation of shifted upper orbit sequences.
- `Papers.arxiv_2403_14230.iterPoly`, `Papers.arxiv_2403_14230.hasDerivAt_iterPoly`, and
  `Papers.arxiv_2403_14230.abs_iterPoly_sub_le`: polynomial-like iterates $P_k(x)$ and Mean
  Value Theorem estimate $|P_n(x) - P_n(y)| \le \frac{5}{2} N^n |x - y|$.
- `Papers.arxiv_2403_14230.ifsMap`, `Papers.arxiv_2403_14230.ifsCodingMap`,
  `Papers.arxiv_2403_14230.ifsAttractorSet`, and
  `Papers.arxiv_2403_14230.dimH_ifsAttractorSet`: homogeneous 1D affine IFS attractor
  $\Lambda_N$ and its exact Hausdorff dimension $\log(N - 2) / \log N$ for $N \ge 4$.

## Source correspondence

- `240321alpha_beta_Hausdorff.tex` (`arXiv:2403.14230v1`):
  - Separation gap $\Delta_N(x, y)$ and uniform positive bound: Section 3.
  - Polynomial-like iterates $P_k(x)$ and MVT estimate: Section 3.
  - Homogeneous IFS attractor and Hausdorff dimension: Section 3.

## Formalization Notes

See `README.md#formalization-notes` for source formula discrepancies documented separately.
-/

@[expose] public section

namespace Papers.arxiv_2403_14230

open Filter MeasureTheory
open scoped ENNReal NNReal Topology
section GapAndIterates

private lemma summable_const_div_pow_succ (c : ℝ) {β : ℝ} (hβ : 1 < β) :
    Summable fun j : ℕ ↦ c / β ^ (j + 1) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hr : 0 ≤ β⁻¹ := by positivity
  have hr1 : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  refine ((hasSum_geometric_of_lt_one hr hr1).summable.mul_left (c * β⁻¹)).congr fun j ↦ ?_
  rw [pow_succ', div_eq_mul_inv, mul_inv, inv_pow]; ring

private lemma summable_const_div_pow_add_two (c : ℝ) {β : ℝ} (hβ : 1 < β) :
    Summable fun j : ℕ ↦ c / β ^ (j + 2) := by
  refine ((summable_const_div_pow_succ c hβ).mul_left β⁻¹).congr fun j ↦ ?_
  rw [pow_succ', div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

/-- Branch 1 of the separation gap function $\Delta_N(x, y)$:
$\bigl(\frac{2 - \alpha(x)}{x} + \sum_{k=2}^\infty \frac{1 - \alpha(x)}{x^k}\bigr)
- \bigl(\frac{1 - \alpha(y)}{y} + \sum_{k=2}^\infty \frac{N - 2 - \alpha(y)}{y^k}\bigr)$. -/
noncomputable def deltaBranch₁ (u : ℕ → ℕ) (N : ℕ) (x y : ℝ) : ℝ :=
  ((2 - alphaParam u x) / x + ∑' k : ℕ, (1 - alphaParam u x) / x ^ (k + 2)) -
    ((1 - alphaParam u y) / y + ∑' k : ℕ, ((N : ℝ) - 2 - alphaParam u y) / y ^ (k + 2))

/-- Branch 2 of the separation gap function $\Delta_N(x, y)$:
$\bigl(\frac{N - 2 - \alpha(y)}{y} + \sum_{k=2}^\infty \frac{1 - \alpha(y)}{y^k}\bigr)
- \bigl(\frac{N - 3 - \alpha(x)}{x} + \sum_{k=2}^\infty \frac{N - 2 - \alpha(x)}{x^k}\bigr)$. -/
noncomputable def deltaBranch₂ (u : ℕ → ℕ) (N : ℕ) (x y : ℝ) : ℝ :=
  (((N : ℝ) - 2 - alphaParam u y) / y + ∑' k : ℕ, (1 - alphaParam u y) / y ^ (k + 2)) -
    (((N : ℝ) - 3 - alphaParam u x) / x + ∑' k : ℕ, ((N : ℝ) - 2 - alphaParam u x) / x ^ (k + 2))

/-- Separation gap function $\Delta_N(x, y) := \min(\mathrm{deltaBranch}_1, \mathrm{deltaBranch}_2)$
from Section 3 of the source paper. -/
noncomputable def deltaGap (u : ℕ → ℕ) (N : ℕ) (x y : ℝ) : ℝ :=
  min (deltaBranch₁ u N x y) (deltaBranch₂ u N x y)

/-- Explicit unfolding equation for `deltaGap`. -/
lemma deltaGap_def :
    deltaGap = fun (u : ℕ → ℕ) (N : ℕ) (x y : ℝ) ↦
      min (deltaBranch₁ u N x y) (deltaBranch₂ u N x y) :=
  rfl

/-- Pointwise evaluation formula for `deltaGap`. -/
@[simp, grind =]
lemma deltaGap_apply (u : ℕ → ℕ) (N : ℕ) (x y : ℝ) :
    deltaGap u N x y = min (deltaBranch₁ u N x y) (deltaBranch₂ u N x y) :=
  rfl

/-- Diagonal closed form of `deltaBranch₁` for `1 < x`. -/
private lemma deltaBranch₁_diag (u : ℕ → ℕ) (N : ℕ) {x : ℝ} (hx : 1 < x) :
    deltaBranch₁ u N x x = (1 / x) * (1 - ((N : ℝ) - 3) / (x - 1)) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hsub0 : x - 1 ≠ 0 := (sub_pos.mpr hx).ne'
  rw [deltaBranch₁, tsum_const_div_pow_add_two _ hx, tsum_const_div_pow_add_two _ hx]
  field_simp [hx0.ne', hsub0]
  ring

/-- Diagonal closed form of `deltaBranch₂` for `1 < x`. -/
private lemma deltaBranch₂_diag (u : ℕ → ℕ) (N : ℕ) {x : ℝ} (hx : 1 < x) :
    deltaBranch₂ u N x x = (1 / x) * (1 - ((N : ℝ) - 3) / (x - 1)) := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hsub0 : x - 1 ≠ 0 := (sub_pos.mpr hx).ne'
  rw [deltaBranch₂, tsum_const_div_pow_add_two _ hx, tsum_const_div_pow_add_two _ hx]
  field_simp [hx0.ne', hsub0]
  ring

/-- Exact diagonal identity for $\Delta_N(x, x)$ when $x > 1$. -/
lemma deltaGap_self (u : ℕ → ℕ) (N : ℕ) {x : ℝ} (hx : 1 < x) :
    deltaGap u N x x = (1 / x) * (1 - ((N : ℝ) - 3) / (x - 1)) := by
  rw [deltaGap_apply, deltaBranch₁_diag u N hx, deltaBranch₂_diag u N hx, min_self]

/-- Lower bound constant $C_N := \frac{1}{N} \left(1 - \frac{N - 3}{N - 2 - \alpha_N}\right)$
(from Section 3). -/
noncomputable def gapConst (K N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * (1 - ((N : ℝ) - 3) / ((N : ℝ) - 2 - alphaBound K N))

/-- Explicit unfolding equation for `gapConst`. -/
lemma gapConst_def (K N : ℕ) :
    gapConst K N = (1 / (N : ℝ)) * (1 - ((N : ℝ) - 3) / ((N : ℝ) - 2 - alphaBound K N)) :=
  rfl

/-- Pointwise evaluation formula for `gapConst`. -/
@[simp, grind =]
lemma gapConst_apply (K N : ℕ) :
    gapConst K N = (1 / (N : ℝ)) * (1 - ((N : ℝ) - 3) / ((N : ℝ) - 2 - alphaBound K N)) :=
  rfl

/-- Positivity of `gapConst K N` for `K + 3 ≤ N`:
since $\alpha_N = K / (N - 2) < 1$, we have $(N - 3) < (N - 2 - \alpha_N)$, so
$1 - (N - 3) / (N - 2 - \alpha_N) > 0$. -/
lemma gapConst_pos {K N : ℕ} (hN : K + 3 ≤ N) : 0 < gapConst K N := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
  have hlt1 : alphaBound K N < 1 := alphaBound_lt_one hN
  have hden : (N : ℝ) - 3 < (N : ℝ) - 2 - alphaBound K N := by linarith
  have hden_pos : 0 < (N : ℝ) - 2 - alphaBound K N := by linarith
  have hfrac_lt : ((N : ℝ) - 3) / ((N : ℝ) - 2 - alphaBound K N) < 1 :=
    (div_lt_one hden_pos).mpr hden
  rw [gapConst_apply]
  exact mul_pos (one_div_pos.mpr (by linarith)) (sub_pos.mpr hfrac_lt)

/-- Lower bound `gapConst K N ≤ deltaGap u N x x` on `Set.Icc ((N : ℝ) - 1 - alphaBound K N) N`
for `K + 3 ≤ N`. -/
lemma gapConst_le_deltaGap_self (u : ℕ → ℕ) {K N : ℕ} (hN : K + 3 ≤ N) {x : ℝ}
    (hx_lo : (N : ℝ) - 1 - alphaBound K N ≤ x) (hx_hi : x ≤ (N : ℝ)) :
    gapConst K N ≤ deltaGap u N x x := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
  have hlt1 : alphaBound K N < 1 := alphaBound_lt_one hN
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hden0 : 0 < (N : ℝ) - 2 - alphaBound K N := by linarith
  have h1x : 1 / (N : ℝ) ≤ 1 / x := one_div_le_one_div_of_le hx0 hx_hi
  have hfrac_le : ((N : ℝ) - 3) / (x - 1) ≤ ((N : ℝ) - 3) / ((N : ℝ) - 2 - alphaBound K N) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hN3) hden0 (by linarith)
  have hfactor1 : 0 ≤ 1 - ((N : ℝ) - 3) / ((N : ℝ) - 2 - alphaBound K N) :=
    sub_nonneg.mpr ((div_le_one hden0).mpr (by linarith))
  rw [deltaGap_self u N hx1, gapConst_apply]
  exact mul_le_mul h1x (sub_le_sub_left hfrac_le 1) hfactor1 (by positivity)

/-- Strict diagonal lower bound `gapConst K N < deltaGap u N x x` on
`Ioc (N - 1 - alphaBound K N) N` with `x < N` for `K + 3 ≤ N`. -/
lemma gapConst_lt_deltaGap_self (u : ℕ → ℕ) {K N : ℕ} (hN : K + 3 ≤ N) {x : ℝ}
    (hx_lo : (N : ℝ) - 1 - alphaBound K N ≤ x) (hx_hi : x < (N : ℝ)) :
    gapConst K N < deltaGap u N x x := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
  have hlt1 : alphaBound K N < 1 := alphaBound_lt_one hN
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hden0 : 0 < (N : ℝ) - 2 - alphaBound K N := by linarith
  have h1x : 1 / (N : ℝ) < 1 / x := one_div_lt_one_div_of_lt hx0 hx_hi
  have hfrac_le : ((N : ℝ) - 3) / (x - 1) ≤ ((N : ℝ) - 3) / ((N : ℝ) - 2 - alphaBound K N) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hN3) hden0 (by linarith)
  have hfactor1 : 0 < 1 - ((N : ℝ) - 3) / ((N : ℝ) - 2 - alphaBound K N) :=
    sub_pos.mpr ((div_lt_one hden0).mpr (by linarith))
  have hfactor2 : 1 - ((N : ℝ) - 3) / ((N : ℝ) - 2 - alphaBound K N) ≤
      1 - ((N : ℝ) - 3) / (x - 1) := by linarith
  have hfactor2_pos : 0 < 1 - ((N : ℝ) - 3) / (x - 1) := hfactor1.trans_le hfactor2
  rw [deltaGap_self u N hx1, gapConst_apply]
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h1x hfactor2 (by positivity) hfactor2_pos

/-- Closed-form algebraic expression for `deltaBranch₁` on `(1, ∞) × (1, ∞)`. -/
private lemma deltaBranch₁_eq (u : ℕ → ℕ) (N : ℕ) {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    deltaBranch₁ u N x y =
      ((2 - alphaParam u x) / x + (1 - alphaParam u x) / (x * (x - 1))) -
        ((1 - alphaParam u y) / y + ((N : ℝ) - 2 - alphaParam u y) / (y * (y - 1))) := by
  rw [deltaBranch₁, tsum_const_div_pow_add_two _ hx, tsum_const_div_pow_add_two _ hy]

/-- Closed-form algebraic expression for `deltaBranch₂` on `(1, ∞) × (1, ∞)`. -/
private lemma deltaBranch₂_eq (u : ℕ → ℕ) (N : ℕ) {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    deltaBranch₂ u N x y =
      (((N : ℝ) - 2 - alphaParam u y) / y + (1 - alphaParam u y) / (y * (y - 1))) -
        (((N : ℝ) - 3 - alphaParam u x) / x + ((N : ℝ) - 2 - alphaParam u x) / (x * (x - 1))) := by
  rw [deltaBranch₂, tsum_const_div_pow_add_two _ hy, tsum_const_div_pow_add_two _ hx]

/-- Continuity of `deltaGap u N` on `Set.Ioi 1 ×ˢ Set.Ioi 1`. -/
lemma continuousOn_deltaGap {u : ℕ → ℕ} {K : ℕ} (hu0 : u 0 = 0) (huK : ∀ i, u i ≤ K) (N : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deltaGap u N p.1 p.2) (Set.Ioi 1 ×ˢ Set.Ioi 1) := by
  have hα₁ : ContinuousOn (fun p : ℝ × ℝ ↦ alphaParam u p.1) (Set.Ioi 1 ×ˢ Set.Ioi 1) :=
    (continuousOn_alphaParam hu0 huK).comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hα₂ : ContinuousOn (fun p : ℝ × ℝ ↦ alphaParam u p.2) (Set.Ioi 1 ×ˢ Set.Ioi 1) :=
    (continuousOn_alphaParam hu0 huK).comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  have hx0 : ∀ p ∈ (Set.Ioi (1 : ℝ) ×ˢ Set.Ioi (1 : ℝ)), p.1 ≠ 0 :=
    fun _ hp ↦ (zero_lt_one.trans hp.1).ne'
  have hy0 : ∀ p ∈ (Set.Ioi (1 : ℝ) ×ˢ Set.Ioi (1 : ℝ)), p.2 ≠ 0 :=
    fun _ hp ↦ (zero_lt_one.trans hp.2).ne'
  have hx1 : ∀ p ∈ (Set.Ioi (1 : ℝ) ×ˢ Set.Ioi (1 : ℝ)), p.1 * (p.1 - 1) ≠ 0 :=
    fun _ hp ↦ mul_ne_zero (zero_lt_one.trans hp.1).ne'
      (sub_ne_zero.mpr (Set.mem_Ioi.mp hp.1).ne')
  have hy1 : ∀ p ∈ (Set.Ioi (1 : ℝ) ×ˢ Set.Ioi (1 : ℝ)), p.2 * (p.2 - 1) ≠ 0 :=
    fun _ hp ↦ mul_ne_zero (zero_lt_one.trans hp.2).ne'
      (sub_ne_zero.mpr (Set.mem_Ioi.mp hp.2).ne')
  have hb₁ : ContinuousOn (fun p : ℝ × ℝ ↦ deltaBranch₁ u N p.1 p.2)
      (Set.Ioi 1 ×ˢ Set.Ioi 1) := by
    refine ContinuousOn.congr ?_ fun p hp ↦ deltaBranch₁_eq u N hp.1 hp.2
    exact (((continuousOn_const.sub hα₁).div continuous_fst.continuousOn hx0).add
      ((continuousOn_const.sub hα₁).div
        (continuous_fst.continuousOn.mul (continuous_fst.continuousOn.sub continuousOn_const))
        hx1)).sub
      (((continuousOn_const.sub hα₂).div continuous_snd.continuousOn hy0).add
        ((continuousOn_const.sub hα₂).div
          (continuous_snd.continuousOn.mul (continuous_snd.continuousOn.sub continuousOn_const))
          hy1))
  have hb₂ : ContinuousOn (fun p : ℝ × ℝ ↦ deltaBranch₂ u N p.1 p.2)
      (Set.Ioi 1 ×ˢ Set.Ioi 1) := by
    refine ContinuousOn.congr ?_ fun p hp ↦ deltaBranch₂_eq u N hp.1 hp.2
    exact (((continuousOn_const.sub hα₂).div continuous_snd.continuousOn hy0).add
      ((continuousOn_const.sub hα₂).div
        (continuous_snd.continuousOn.mul (continuous_snd.continuousOn.sub continuousOn_const))
        hy1)).sub
      (((continuousOn_const.sub hα₁).div continuous_fst.continuousOn hx0).add
        ((continuousOn_const.sub hα₁).div
          (continuous_fst.continuousOn.mul (continuous_fst.continuousOn.sub continuousOn_const))
          hx1))
  exact hb₁.inf hb₂

/-- Uniform positive lower bound `gapConst K N / 2 ≤ deltaGap u N x y` for nearby points in
`[N - 1 - alphaBound K N, N]`. -/
lemma exists_pos_deltaGap_ge_half {u : ℕ → ℕ} {K N : ℕ} (hu0 : u 0 = 0) (huK : ∀ i, u i ≤ K)
    (hN : K + 3 ≤ N) :
    ∃ δ > 0, ∀ x ∈ Set.Icc ((N : ℝ) - 1 - alphaBound K N) (N : ℝ),
      ∀ y ∈ Set.Icc ((N : ℝ) - 1 - alphaBound K N) (N : ℝ),
      |x - y| ≤ δ → gapConst K N / 2 ≤ deltaGap u N x y := by
  let a₀ : ℝ := (N : ℝ) - 1 - alphaBound K N
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
  have h1_lt : 1 < a₀ := by dsimp only [a₀]; linarith [alphaBound_lt_one hN]
  have hsub_prod : Set.Icc a₀ (N : ℝ) ×ˢ Set.Icc a₀ (N : ℝ) ⊆ Set.Ioi 1 ×ˢ Set.Ioi 1 :=
    Set.prod_mono (fun _ hx ↦ h1_lt.trans_le hx.1) (fun _ hy ↦ h1_lt.trans_le hy.1)
  have hunif : UniformContinuousOn (fun p : ℝ × ℝ ↦ deltaGap u N p.1 p.2)
      (Set.Icc a₀ (N : ℝ) ×ˢ Set.Icc a₀ (N : ℝ)) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      ((continuousOn_deltaGap hu0 huK N).mono hsub_prod)
  obtain ⟨δ₀, hδ₀, hδ₀_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif
    (gapConst K N / 2) (half_pos (gapConst_pos hN))
  refine ⟨δ₀ / 2, half_pos hδ₀, fun x hx y hy hxy ↦ ?_⟩
  have hdist : dist (x, y) (x, x) < δ₀ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_sub_comm]
    exact max_lt (by linarith) (hxy.trans_lt (half_lt_self hδ₀))
  have hdiff := hδ₀_unif (x, y) ⟨hx, hy⟩ (x, x) ⟨hx, hx⟩ hdist
  rw [Real.dist_eq, abs_sub_lt_iff] at hdiff
  linarith [gapConst_le_deltaGap_self u hN hx.1 hx.2]

/-- Gap lower bound on differing shifted `upperOrbitSeq` values when `1 < x ≤ y`. -/
lemma deltaGap_le_abs_sub_upperOrbitSeq {u v v' : ℕ → ℕ} {N n : ℕ} {x y : ℝ}
    (hx : 1 < x) (hxy : x ≤ y)
    (hv : ∀ k, n + 1 ≤ k → 1 ≤ v k ∧ v k ≤ N - 2)
    (hv' : ∀ k, n + 1 ≤ k → 1 ≤ v' k ∧ v' k ≤ N - 2)
    (hne : v (n + 1) ≠ v' (n + 1)) :
    deltaGap u N x y ≤ |upperOrbitSeq u v x (n + 1) - upperOrbitSeq u v' y (n + 1)| := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy : 1 < y := hx.trans_le hxy
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hv_le : ∀ k, v (n + 1 + k) ≤ N - 2 := fun k ↦ (hv (n + 1 + k) (by omega)).2
  have hv'_le : ∀ k, v' (n + 1 + k) ≤ N - 2 := fun k ↦ (hv' (n + 1 + k) (by omega)).2
  have hsv : Summable fun k : ℕ ↦ ((v (n + 1 + k) : ℝ) - alphaParam u x) / x ^ (k + 1) :=
    ((summable_u_div_pow hv_le hx).sub (summable_const_div_pow_succ (alphaParam u x) hx)).congr
      fun k ↦ by rw [sub_div]
  have hsv' : Summable fun k : ℕ ↦ ((v' (n + 1 + k) : ℝ) - alphaParam u y) / y ^ (k + 1) :=
    ((summable_u_div_pow hv'_le hy).sub (summable_const_div_pow_succ (alphaParam u y) hy)).congr
      fun k ↦ by rw [sub_div]
  have hsv_shift : Summable fun k : ℕ ↦ ((v (n + 2 + k) : ℝ) - alphaParam u x) / x ^ (k + 2) :=
    ((summable_nat_add_iff 1).mpr hsv).congr fun k ↦ by
      rw [show n + 1 + (k + 1) = n + 2 + k by omega]
  have hsv'_shift : Summable fun k : ℕ ↦
      ((v' (n + 2 + k) : ℝ) - alphaParam u y) / y ^ (k + 2) :=
    ((summable_nat_add_iff 1).mpr hsv').congr fun k ↦ by
      rw [show n + 1 + (k + 1) = n + 2 + k by omega]
  have hsum_v : upperOrbitSeq u v x (n + 1) =
      ((v (n + 1) : ℝ) - alphaParam u x) / x +
        ∑' k : ℕ, ((v (n + 2 + k) : ℝ) - alphaParam u x) / x ^ (k + 2) := by
    rw [upperOrbitSeq_apply, hsv.tsum_eq_zero_add, add_zero, pow_one]
    exact congrArg _ (tsum_congr fun k ↦ by rw [show n + 1 + (k + 1) = n + 2 + k by omega])
  have hsum_v' : upperOrbitSeq u v' y (n + 1) =
      ((v' (n + 1) : ℝ) - alphaParam u y) / y +
        ∑' k : ℕ, ((v' (n + 2 + k) : ℝ) - alphaParam u y) / y ^ (k + 2) := by
    rw [upperOrbitSeq_apply, hsv'.tsum_eq_zero_add, add_zero, pow_one]
    exact congrArg _ (tsum_congr fun k ↦ by rw [show n + 1 + (k + 1) = n + 2 + k by omega])
  have htail_v_ge : ∑' k : ℕ, (1 - alphaParam u x) / x ^ (k + 2) ≤
      ∑' k : ℕ, ((v (n + 2 + k) : ℝ) - alphaParam u x) / x ^ (k + 2) := by
    refine (summable_const_div_pow_add_two _ hx).tsum_le_tsum (fun k ↦ ?_) hsv_shift
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hx0.le _)
    have : (1 : ℝ) ≤ v (n + 2 + k) := by exact_mod_cast (hv (n + 2 + k) (by omega)).1
    linarith
  have htail_v_le : ∑' k : ℕ, ((v (n + 2 + k) : ℝ) - alphaParam u x) / x ^ (k + 2) ≤
      ∑' k : ℕ, ((N : ℝ) - 2 - alphaParam u x) / x ^ (k + 2) := by
    refine hsv_shift.tsum_le_tsum (fun k ↦ ?_) (summable_const_div_pow_add_two _ hx)
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hx0.le _)
    have hleN : (v (n + 2 + k) : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by
      exact_mod_cast (hv (n + 2 + k) (by omega)).2
    have h2N : 2 ≤ N := by
      have h1 := (hv (n + 1) (by omega)).1; have h2 := (hv (n + 1) (by omega)).2; omega
    rw [Nat.cast_sub h2N, Nat.cast_two] at hleN; linarith
  have htail_v'_ge : ∑' k : ℕ, (1 - alphaParam u y) / y ^ (k + 2) ≤
      ∑' k : ℕ, ((v' (n + 2 + k) : ℝ) - alphaParam u y) / y ^ (k + 2) := by
    refine (summable_const_div_pow_add_two _ hy).tsum_le_tsum (fun k ↦ ?_) hsv'_shift
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hy0.le _)
    have : (1 : ℝ) ≤ v' (n + 2 + k) := by exact_mod_cast (hv' (n + 2 + k) (by omega)).1
    linarith
  have htail_v'_le : ∑' k : ℕ, ((v' (n + 2 + k) : ℝ) - alphaParam u y) / y ^ (k + 2) ≤
      ∑' k : ℕ, ((N : ℝ) - 2 - alphaParam u y) / y ^ (k + 2) := by
    refine hsv'_shift.tsum_le_tsum (fun k ↦ ?_) (summable_const_div_pow_add_two _ hy)
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hy0.le _)
    have hleN : (v' (n + 2 + k) : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by
      exact_mod_cast (hv' (n + 2 + k) (by omega)).2
    have h2N : 2 ≤ N := by
      have h1 := (hv' (n + 1) (by omega)).1; have h2 := (hv' (n + 1) (by omega)).2; omega
    rw [Nat.cast_sub h2N, Nat.cast_two] at hleN; linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hhead : ((N : ℝ) - 2 - alphaParam u y) / y - ((N : ℝ) - 3 - alphaParam u x) / x ≤
        ((v' (n + 1) : ℝ) - alphaParam u y) / y - ((v (n + 1) : ℝ) - alphaParam u x) / x := by
      have ha : (v (n + 1) : ℝ) + 1 ≤ v' (n + 1) := by exact_mod_cast hlt
      have hv'N : v' (n + 1) ≤ N - 2 := (hv' (n + 1) (by omega)).2
      have haN : (v (n + 1) : ℝ) ≤ (N : ℝ) - 3 := by
        have : (v (n + 1) : ℝ) ≤ ((N - 3 : ℕ) : ℝ) :=
          by exact_mod_cast (by omega : v (n + 1) ≤ N - 3)
        rwa [Nat.cast_sub (by omega : 3 ≤ N), Nat.cast_ofNat] at this
      have hinv : 1 / y ≤ 1 / x := one_div_le_one_div_of_le hx0 hxy
      have hdiff_id :
          (((v' (n + 1) : ℝ) - alphaParam u y) / y - ((v (n + 1) : ℝ) - alphaParam u x) / x) -
            ((((N : ℝ) - 2 - alphaParam u y) / y - ((N : ℝ) - 3 - alphaParam u x) / x)) =
            ((v' (n + 1) : ℝ) - ((v (n + 1) : ℝ) + 1)) / y +
              (((N : ℝ) - 3) - (v (n + 1) : ℝ)) * (1 / x - 1 / y) := by ring
      have t1 : 0 ≤ ((v' (n + 1) : ℝ) - ((v (n + 1) : ℝ) + 1)) / y :=
        div_nonneg (by linarith) hy0.le
      have t2 : 0 ≤ (((N : ℝ) - 3) - (v (n + 1) : ℝ)) * (1 / x - 1 / y) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr hinv)
      linarith
    have hbranch : deltaBranch₂ u N x y ≤
        upperOrbitSeq u v' y (n + 1) - upperOrbitSeq u v x (n + 1) := by
      rw [deltaBranch₂, hsum_v, hsum_v']; linarith
    have hneg : deltaBranch₂ u N x y ≤
        |upperOrbitSeq u v x (n + 1) - upperOrbitSeq u v' y (n + 1)| := by
      rw [abs_sub_comm]; exact hbranch.trans (le_abs_self _)
    exact (min_le_right _ _).trans hneg
  · have hhead : (2 - alphaParam u x) / x - (1 - alphaParam u y) / y ≤
        ((v (n + 1) : ℝ) - alphaParam u x) / x - ((v' (n + 1) : ℝ) - alphaParam u y) / y := by
      have ha : (v' (n + 1) : ℝ) + 1 ≤ v (n + 1) := by exact_mod_cast hgt
      have hb1 : (1 : ℝ) ≤ v' (n + 1) := by exact_mod_cast (hv' (n + 1) (by omega)).1
      have hinv : 1 / y ≤ 1 / x := one_div_le_one_div_of_le hx0 hxy
      have hdiff_id :
          (((v (n + 1) : ℝ) - alphaParam u x) / x - ((v' (n + 1) : ℝ) - alphaParam u y) / y) -
            ((2 - alphaParam u x) / x - (1 - alphaParam u y) / y) =
            ((v (n + 1) : ℝ) - ((v' (n + 1) : ℝ) + 1)) / x +
              ((v' (n + 1) : ℝ) - 1) * (1 / x - 1 / y) := by ring
      have t1 : 0 ≤ ((v (n + 1) : ℝ) - ((v' (n + 1) : ℝ) + 1)) / x :=
        div_nonneg (by linarith) hx0.le
      have t2 : 0 ≤ ((v' (n + 1) : ℝ) - 1) * (1 / x - 1 / y) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr hinv)
      linarith
    have hbranch : deltaBranch₁ u N x y ≤
        upperOrbitSeq u v x (n + 1) - upperOrbitSeq u v' y (n + 1) := by
      rw [deltaBranch₁, hsum_v, hsum_v']; linarith
    exact (min_le_left _ _).trans (hbranch.trans (le_abs_self _))

/-- Polynomial-like iterates $P_k(x)$ defined by $P_0(x) = x + \alpha(x) - v_0$ and
$P_{k+1}(x) = x P_k(x) + \alpha(x) - v_{k+1}$ (matching $T_{\alpha(x), x}^{k+1}(1)$). -/
noncomputable def iterPoly (u v : ℕ → ℕ) (x : ℝ) : ℕ → ℝ
  | 0 => x + alphaParam u x - (v 0 : ℝ)
  | k + 1 => x * iterPoly u v x k + alphaParam u x - (v (k + 1) : ℝ)

/-- Base unfolding equation for `iterPoly` at `0`. -/
@[simp, grind =]
lemma iterPoly_zero (u v : ℕ → ℕ) (x : ℝ) :
    iterPoly u v x 0 = x + alphaParam u x - (v 0 : ℝ) :=
  rfl

/-- Recursive unfolding equation for `iterPoly` at `k + 1`. -/
@[simp, grind =]
lemma iterPoly_succ (u v : ℕ → ℕ) (x : ℝ) (k : ℕ) :
    iterPoly u v x (k + 1) = x * iterPoly u v x k + alphaParam u x - (v (k + 1) : ℝ) :=
  rfl

/-- `iterPoly u v x k` depends only on the prefix `(v 0, ..., v k)`. -/
lemma iterPoly_congr (u : ℕ → ℕ) {v v' : ℕ → ℕ} {x : ℝ} {k : ℕ}
    (h : ∀ i ≤ k, v i = v' i) :
    iterPoly u v x k = iterPoly u v' x k := by
  induction k with
  | zero => simp [h 0 le_rfl]
  | succ k ih =>
    simp only [iterPoly_succ, ih fun i hi ↦ h i (Nat.le_succ_of_le hi), h (k + 1) le_rfl]

/-- Identification `iterPoly u v β k = upperOrbitSeq u v β (k + 1)` when `upperOrbitSeq` satisfies
the orbit recurrence from `upperOrbitSeq u v β 0 = 1`. -/
lemma iterPoly_eq_upperOrbitSeq_succ {u v : ℕ → ℕ} {β : ℝ} (h0 : upperOrbitSeq u v β 0 = 1)
    (hrec : ∀ n : ℕ, β * upperOrbitSeq u v β n + alphaParam u β =
      (v n : ℝ) + upperOrbitSeq u v β (n + 1)) (k : ℕ) :
    iterPoly u v β k = upperOrbitSeq u v β (k + 1) := by
  induction k with
  | zero =>
    have h := hrec 0; rw [h0, mul_one] at h; simp only [iterPoly_zero]; linarith
  | succ k ih =>
    have h := hrec (k + 1); simp only [iterPoly_succ, ih]; linarith

/-- Explicit derivative formula for `x ↦ iterPoly u v x n` at any `x > 1`. -/
lemma hasDerivAt_iterPoly {u v : ℕ → ℕ} {K : ℕ} (hu0 : u 0 = 0) (huK : ∀ i, u i ≤ K)
    {x : ℝ} (hx : 1 < x) (n : ℕ) :
    HasDerivAt (fun t : ℝ ↦ iterPoly u v t n)
      ((1 + deriv (alphaParam u) x) * x ^ n +
        ∑ j ∈ Finset.range n, x ^ (n - 1 - j) * (iterPoly u v x j + deriv (alphaParam u) x)) x := by
  have hα := hasDerivAt_alphaParam hu0 huK hx
  have hα' : HasDerivAt (alphaParam u) (deriv (alphaParam u) x) x := by
    rw [hα.deriv]; exact hα
  induction n with
  | zero =>
    refine ((hasDerivAt_id x).add hα').sub_const (v 0 : ℝ) |>.congr_deriv ?_
    simp
  | succ n ih =>
    have hcomb := (((hasDerivAt_id x).mul ih).add hα').sub_const (v (n + 1) : ℝ)
    refine hcomb.congr_deriv ?_
    rw [Finset.sum_range_succ, show n + 1 - 1 - n = 0 by omega, pow_zero, one_mul, id_eq, one_mul]
    have hsum1 : ∑ j ∈ Finset.range n,
        x ^ (n + 1 - 1 - j) * (iterPoly u v x j + deriv (alphaParam u) x) =
        ∑ j ∈ Finset.range n, x ^ (n - j) * (iterPoly u v x j + deriv (alphaParam u) x) :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [Nat.add_sub_cancel]
    have hsum2 :
        x * ∑ j ∈ Finset.range n, x ^ (n - 1 - j) * (iterPoly u v x j + deriv (alphaParam u) x) =
        ∑ j ∈ Finset.range n, x ^ (n - j) * (iterPoly u v x j + deriv (alphaParam u) x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n := Finset.mem_range.mp hj
      rw [← mul_assoc, ← pow_succ', show n - 1 - j + 1 = n - j by omega]
    rw [hsum1, mul_add, hsum2, pow_succ']
    ring

/-- Geometric sum bound `∑ j ∈ Finset.range n, x ^ (n - 1 - j) ≤ x ^ n - 1` when `2 ≤ x`. -/
private lemma sum_pow_rev_le {x : ℝ} (hx : 2 ≤ x) (n : ℕ) :
    ∑ j ∈ Finset.range n, x ^ (n - 1 - j) ≤ x ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show n + 1 - 1 - n = 0 by omega, pow_zero]
    have hsum1 : ∑ j ∈ Finset.range n, x ^ (n + 1 - 1 - j) =
        ∑ j ∈ Finset.range n, x ^ (n - j) :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [Nat.add_sub_cancel]
    have hsum2 : ∑ j ∈ Finset.range n, x ^ (n - j) =
        x * ∑ j ∈ Finset.range n, x ^ (n - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n := Finset.mem_range.mp hj
      rw [← pow_succ', show n - 1 - j + 1 = n - j by omega]
    rw [hsum1, hsum2, pow_succ']
    have hmul : x * ∑ j ∈ Finset.range n, x ^ (n - 1 - j) ≤ x * (x ^ n - 1) :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ x) (n := n)]

/-- Mean Value Theorem bound on `|iterPoly u v x n - iterPoly u v y n|` for `2 ≤ x < y ≤ N`,
`K + 1 ≤ x`, provided `iterPoly` stays in `[0, 1]` at both endpoints up to `n`. -/
lemma abs_iterPoly_sub_le {u v : ℕ → ℕ} {K N : ℕ} (hu0 : u 0 = 0) (huK : ∀ i, u i ≤ K)
    {x y : ℝ} (hx2 : 2 ≤ x) (hxK : (K : ℝ) + 1 ≤ x) (hxy : x < y) (hyN : y ≤ (N : ℝ))
    (n : ℕ) (hx_mem : ∀ k ≤ n, iterPoly u v x k ∈ Set.Icc (0 : ℝ) 1)
    (hy_mem : ∀ k ≤ n, iterPoly u v y k ∈ Set.Icc (0 : ℝ) 1) :
    |iterPoly u v x n - iterPoly u v y n| ≤ (5 / 2 : ℝ) * (N : ℝ) ^ n * |x - y| := by
  have hbound_deriv : ∀ k ≤ n, ∀ t ∈ Set.Icc x y,
      (3 / 4 : ℝ) ≤ deriv (fun s ↦ iterPoly u v s k) t ∧
        iterPoly u v t k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    induction k with
    | zero =>
      intro hk t ht
      have hd_pos : ∀ s ∈ Set.Icc x y, (3 / 4 : ℝ) ≤ deriv (fun r ↦ iterPoly u v r 0) s := by
        intro s hs
        have hs1 : 1 < s := by linarith [hx2, hs.1]
        have hs_d := (hasDerivAt_iterPoly (v := v) hu0 huK hs1 0).deriv
        have hs_α := abs_deriv_alphaParam_le_quarter hu0 huK (hx2.trans hs.1) (hxK.trans hs.1)
        rw [hs_d, pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, add_zero]
        linarith [neg_abs_le (deriv (alphaParam u) s)]
      have hmono : MonotoneOn (fun s ↦ iterPoly u v s 0) (Set.Icc x y) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc x y) ?_ ?_ ?_
        · exact ContinuousOn.sub (continuousOn_id.add
            ((continuousOn_alphaParam hu0 huK).mono fun s hs ↦
              by change (1 : ℝ) < s; linarith [hx2, hs.1]))
            continuousOn_const
        · intro s hs
          exact (hasDerivAt_iterPoly (v := v) hu0 huK
            (by have : 2 ≤ s := hx2.trans (interior_subset hs).1; linarith)
            0).differentiableAt.differentiableWithinAt
        · intro s hs
          exact le_trans (by norm_num) (hd_pos s (interior_subset hs))
      have hleft := hmono ⟨le_rfl, hxy.le⟩ ht ht.1
      have hright := hmono ht ⟨hxy.le, le_rfl⟩ ht.2
      exact ⟨hd_pos t ht, (hx_mem 0 hk).1.trans hleft, hright.trans (hy_mem 0 hk).2⟩
    | succ k ih =>
      intro hk t ht
      have ih' := fun s hs ↦ ih (Nat.le_of_succ_le hk) s hs
      have hd_pos : ∀ s ∈ Set.Icc x y, (3 / 4 : ℝ) ≤ deriv (fun r ↦ iterPoly u v r (k + 1)) s := by
        intro s hs
        have hs1 : 1 < s := by linarith [hx2, hs.1]
        have hs_ih := ih' s hs
        have hs_α := abs_deriv_alphaParam_le_quarter hu0 huK (hx2.trans hs.1) (hxK.trans hs.1)
        have hd_rec : deriv (fun r ↦ iterPoly u v r (k + 1)) s =
            iterPoly u v s k + s * deriv (fun r ↦ iterPoly u v r k) s + deriv (alphaParam u) s := by
          have hk_d := hasDerivAt_iterPoly (v := v) hu0 huK hs1 k
          have hα_d := hasDerivAt_alphaParam hu0 huK hs1
          have hk_d' : HasDerivAt (fun r ↦ iterPoly u v r k)
              (deriv (fun r ↦ iterPoly u v r k) s) s := by
            rw [hk_d.deriv]; exact hk_d
          have hα_d' : HasDerivAt (alphaParam u) (deriv (alphaParam u) s) s := by
            rw [hα_d.deriv]; exact hα_d
          exact ((((hasDerivAt_id s).mul hk_d').add hα_d').sub_const (v (k + 1) : ℝ)).congr_deriv
            (by rw [one_mul, id_eq]) |>.deriv
        rw [hd_rec]
        have hs2 : 2 ≤ s := hx2.trans hs.1
        nlinarith [hs_ih.1, hs_ih.2.1, neg_abs_le (deriv (alphaParam u) s)]
      have hcont : ContinuousOn (fun s ↦ iterPoly u v s (k + 1)) (Set.Icc x y) := fun s hs ↦
        (hasDerivAt_iterPoly (v := v) hu0 huK
          (by linarith [hx2, hs.1]) (k + 1)).continuousAt.continuousWithinAt
      have hmono : MonotoneOn (fun s ↦ iterPoly u v s (k + 1)) (Set.Icc x y) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc x y) hcont ?_ ?_
        · intro s hs
          exact (hasDerivAt_iterPoly (v := v) hu0 huK
            (by have : 2 ≤ s := hx2.trans (interior_subset hs).1; linarith)
            (k + 1)).differentiableAt.differentiableWithinAt
        · intro s hs
          exact le_trans (by norm_num) (hd_pos s (interior_subset hs))
      have hleft := hmono ⟨le_rfl, hxy.le⟩ ht ht.1
      have hright := hmono ht ⟨hxy.le, le_rfl⟩ ht.2
      exact ⟨hd_pos t ht, (hx_mem (k + 1) hk).1.trans hleft, hright.trans (hy_mem (k + 1) hk).2⟩
  have hcont_n : ContinuousOn (fun s ↦ iterPoly u v s n) (Set.Icc x y) := fun s hs ↦
    (hasDerivAt_iterPoly (v := v) hu0 huK
      (by linarith [hx2, hs.1]) n).continuousAt.continuousWithinAt
  have hderiv_n : ∀ s ∈ Set.Ioo x y, HasDerivAt (fun r ↦ iterPoly u v r n)
      (deriv (fun r ↦ iterPoly u v r n) s) s := fun s hs ↦ by
    have hs1 : 1 < s := by linarith [hx2, hs.1]
    have hd := hasDerivAt_iterPoly (v := v) hu0 huK hs1 n
    rw [hd.deriv]; exact hd
  obtain ⟨ξ, hξ_Ioo, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ iterPoly u v s n)
    (fun s ↦ deriv (fun r ↦ iterPoly u v r n) s) hxy hcont_n hderiv_n
  have hξ_Icc : ξ ∈ Set.Icc x y := ⟨hξ_Ioo.1.le, hξ_Ioo.2.le⟩
  have hξ1 : 1 < ξ := by linarith [hx2, hξ_Icc.1]
  have hξ2 : 2 ≤ ξ := hx2.trans hξ_Icc.1
  have hξN : ξ ≤ (N : ℝ) := hξ_Icc.2.trans hyN
  have hξ_d := (hasDerivAt_iterPoly (v := v) hu0 huK hξ1 n).deriv
  have hα_ξ : |deriv (alphaParam u) ξ| ≤ 1 / 4 :=
    abs_deriv_alphaParam_le_quarter hu0 huK hξ2 (hxK.trans hξ_Icc.1)
  have hsum_le :
      |∑ j ∈ Finset.range n, ξ ^ (n - 1 - j) * (iterPoly u v ξ j + deriv (alphaParam u) ξ)| ≤
        (5 / 4 : ℝ) * (ξ ^ n - 1) := by
    calc
      |∑ j ∈ Finset.range n, ξ ^ (n - 1 - j) * (iterPoly u v ξ j + deriv (alphaParam u) ξ)|
          ≤ ∑ j ∈ Finset.range n, |ξ ^ (n - 1 - j) * (iterPoly u v ξ j + deriv (alphaParam u) ξ)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range n, ξ ^ (n - 1 - j) * (5 / 4 : ℝ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_lt : j < n := Finset.mem_range.mp hj
        have hmem := (hbound_deriv j hj_lt.le ξ hξ_Icc).2
        rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith) _)]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)
        rw [abs_le]
        exact ⟨by linarith [hmem.1, neg_abs_le (deriv (alphaParam u) ξ)],
          by linarith [hmem.2, le_abs_self (deriv (alphaParam u) ξ)]⟩
      _ = (5 / 4 : ℝ) * ∑ j ∈ Finset.range n, ξ ^ (n - 1 - j) := by
        rw [← Finset.sum_mul, mul_comm]
      _ ≤ (5 / 4 : ℝ) * (ξ ^ n - 1) := by gcongr; exact sum_pow_rev_le hξ2 n
  have hderiv_le : |deriv (fun r ↦ iterPoly u v r n) ξ| ≤ (5 / 2 : ℝ) * (N : ℝ) ^ n := by
    rw [hξ_d]
    have h1 : |(1 + deriv (alphaParam u) ξ) * ξ ^ n| ≤ (5 / 4 : ℝ) * ξ ^ n := by
      have hξpow : 0 ≤ ξ ^ n := pow_nonneg (by linarith) _
      rw [abs_mul, abs_of_nonneg hξpow]
      refine mul_le_mul_of_nonneg_right ?_ hξpow
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (deriv (alphaParam u) ξ)],
        by linarith [le_abs_self (deriv (alphaParam u) ξ)]⟩
    have h2 : ξ ^ n ≤ (N : ℝ) ^ n := pow_le_pow_left₀ (by linarith) hξN n
    calc
      |(1 + deriv (alphaParam u) ξ) * ξ ^ n +
          ∑ j ∈ Finset.range n, ξ ^ (n - 1 - j) * (iterPoly u v ξ j + deriv (alphaParam u) ξ)|
          ≤ |(1 + deriv (alphaParam u) ξ) * ξ ^ n| +
            |∑ j ∈ Finset.range n, ξ ^ (n - 1 - j) * (iterPoly u v ξ j + deriv (alphaParam u) ξ)| :=
        abs_add_le _ _
      _ ≤ (5 / 4 : ℝ) * ξ ^ n + (5 / 4 : ℝ) * (ξ ^ n - 1) := add_le_add h1 hsum_le
      _ ≤ (5 / 2 : ℝ) * ξ ^ n := by linarith
      _ ≤ (5 / 2 : ℝ) * (N : ℝ) ^ n := by gcongr
  have hsub_ne : y - x ≠ 0 := (sub_pos.mpr hxy).ne'
  have hslope_eq : iterPoly u v x n - iterPoly u v y n =
      deriv (fun r ↦ iterPoly u v r n) ξ * (x - y) := by
    rw [eq_div_iff hsub_ne] at hξ_eq
    linarith
  rw [hslope_eq, abs_mul]
  exact mul_le_mul_of_nonneg_right hderiv_le (abs_nonneg _)

end GapAndIterates

section HomogeneousIFSAttractor

/-- Affine contraction map $\psi_i(x) = (x + i) / N$ on $\mathbb{R}$
for $i \in \{1, \dots, N - 2\}$. -/
noncomputable def ifsMap (N : ℕ) (i : Fin (N - 2)) (x : ℝ) : ℝ :=
  (x + ((i.1 + 1 : ℕ) : ℝ)) / (N : ℝ)

/-- Explicit unfolding equation for `ifsMap`. -/
lemma ifsMap_def (N : ℕ) (i : Fin (N - 2)) (x : ℝ) :
    ifsMap N i x = (x + ((i.1 + 1 : ℕ) : ℝ)) / (N : ℝ) :=
  rfl

/-- Pointwise evaluation formula for `ifsMap`. -/
@[simp, grind =]
lemma ifsMap_apply (N : ℕ) (i : Fin (N - 2)) (x : ℝ) :
    ifsMap N i x = (x + ((i.1 + 1 : ℕ) : ℝ)) / (N : ℝ) :=
  rfl

/-- Canonical limit map $\pi(\alpha) := \sum_{k=0}^\infty (\alpha_k + 1) / N^{k+1}$ from
$\mathbb{N} \to \mathrm{Fin}\,(N - 2)$ into $[0, 1]$. -/
noncomputable def ifsCodingMap (N : ℕ) (α : ℕ → Fin (N - 2)) : ℝ :=
  ∑' k : ℕ, (((α k).1 + 1 : ℕ) : ℝ) / (N : ℝ) ^ (k + 1)

/-- Explicit unfolding equation for `ifsCodingMap`. -/
lemma ifsCodingMap_def (N : ℕ) (α : ℕ → Fin (N - 2)) :
    ifsCodingMap N α = ∑' k : ℕ, (((α k).1 + 1 : ℕ) : ℝ) / (N : ℝ) ^ (k + 1) :=
  rfl

/-- Pointwise evaluation formula for `ifsCodingMap`. -/
@[simp, grind =]
lemma ifsCodingMap_apply (N : ℕ) (α : ℕ → Fin (N - 2)) :
    ifsCodingMap N α = ∑' k : ℕ, (((α k).1 + 1 : ℕ) : ℝ) / (N : ℝ) ^ (k + 1) :=
  rfl

/-- Attractor set $\Lambda_N \subseteq [0, 1]$ of the homogeneous IFS $\{\psi_i\}_{i=1}^{N-2}$,
defined as the image of `ifsCodingMap N`. -/
noncomputable def ifsAttractorSet (N : ℕ) : Set ℝ :=
  Set.range (ifsCodingMap N)

/-- Explicit unfolding equation for `ifsAttractorSet`. -/
lemma ifsAttractorSet_def (N : ℕ) :
    ifsAttractorSet N = Set.range (ifsCodingMap N) :=
  rfl

/-- Membership characterization for `ifsAttractorSet N`. -/
@[simp, grind =]
lemma mem_ifsAttractorSet_iff (N : ℕ) (x : ℝ) :
    x ∈ ifsAttractorSet N ↔ ∃ α : ℕ → Fin (N - 2), ifsCodingMap N α = x :=
  Iff.rfl

/-- Recursive step `ifsCodingMap N α = ifsMap N (α 0) (ifsCodingMap N (fun k ↦ α (k + 1)))`
for `3 ≤ N`. -/
private lemma ifsCodingMap_step {N : ℕ} (hN : 3 ≤ N) (α : ℕ → Fin (N - 2)) :
    ifsCodingMap N α = ifsMap N (α 0) (ifsCodingMap N (fun k ↦ α (k + 1))) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (N : ℝ) ≠ 0 := (zero_lt_one.trans hN1).ne'
  have hs := summable_u_div_pow (u := fun k ↦ (α k).1 + 1) (K := N)
    (fun k ↦ by have := (α k).isLt; omega) hN1
  rw [ifsCodingMap_apply, hs.tsum_eq_zero_add, zero_add, pow_one, ifsMap_apply,
    ifsCodingMap_apply]
  have htail : ∑' k : ℕ, (((α (k + 1)).1 + 1 : ℕ) : ℝ) / (N : ℝ) ^ (k + 1 + 1) =
      (∑' k : ℕ, (((α (k + 1)).1 + 1 : ℕ) : ℝ) / (N : ℝ) ^ (k + 1)) / (N : ℝ) := by
    rw [div_eq_mul_inv, ← tsum_mul_right]
    exact tsum_congr fun k ↦ by rw [pow_succ', div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [htail]
  field_simp [hN0]
  ring

/-- `ifsAttractorSet N` satisfies the self-similarity equation
$\Lambda_N = \bigcup_{i=0}^{N-3} \psi_i(\Lambda_N)$ when $N \ge 3$. -/
lemma ifsAttractorSet_eq_iUnion {N : ℕ} (hN : 3 ≤ N) :
    ifsAttractorSet N = ⋃ i : Fin (N - 2), ifsMap N i '' ifsAttractorSet N := by
  ext x
  simp only [mem_ifsAttractorSet_iff, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨α 0, ifsCodingMap N (fun k ↦ α (k + 1)), ⟨fun k ↦ α (k + 1), rfl⟩,
      (ifsCodingMap_step hN α).symm⟩
  · rintro ⟨i, _, ⟨α, rfl⟩, rfl⟩
    refine ⟨fun k ↦ match k with | 0 => i | k + 1 => α k, ?_⟩
    exact ifsCodingMap_step hN _

/-- Nested-interval identification of `ifsCodingMap N α` with `Dynamics.ifsEval (ifsMap N)`. -/
private lemma ifsCodingMap_mem_ifsEval_Icc {N : ℕ} (hN : 4 ≤ N) (α : ℕ → Fin (N - 2)) (n : ℕ) :
    ifsCodingMap N α ∈ Set.Icc (Dynamics.ifsEval (ifsMap N) n α 0)
      (Dynamics.ifsEval (ifsMap N) n α 1) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hmem_zero : ∀ β : ℕ → Fin (N - 2), ifsCodingMap N β ∈ Set.Icc (0 : ℝ) 1 := fun β ↦ by
    have hs := summable_u_div_pow (u := fun k ↦ (β k).1 + 1) (K := N - 2)
      (fun k ↦ by have := (β k).isLt; omega) hN1
    have hlow : 0 ≤ ifsCodingMap N β :=
      tsum_nonneg fun k ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg hN0.le _)
    have hup : ifsCodingMap N β ≤ 1 := by
      have h1 : (((N : ℝ) - 1) / ((N : ℝ) - 1)) = 1 := div_self (sub_pos.mpr hN1).ne'
      rw [ifsCodingMap_apply, ← h1, ← tsum_const_div_pow_succ ((N : ℝ) - 1) hN1]
      refine hs.tsum_le_tsum (fun k ↦ ?_) (summable_const_div_pow_succ _ hN1)
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hN0.le _)
      have hlt : (β k).1 + 1 ≤ N - 2 := by have := (β k).isLt; omega
      have hcast : (((β k).1 + 1 : ℕ) : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast hlt
      rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_two] at hcast
      linarith
    exact ⟨hlow, hup⟩
  induction n generalizing α with
  | zero => simpa only [Dynamics.ifsEval_zero] using hmem_zero α
  | succ n ih =>
    have ih_tail := ih (fun k ↦ α (k + 1))
    rw [Dynamics.ifsEval_succ_left, Dynamics.ifsEval_succ_left, ifsCodingMap_step (by omega) α,
      ifsMap_apply, ifsMap_apply, ifsMap_apply]
    exact ⟨div_le_div_of_nonneg_right (add_le_add_left ih_tail.1 _) hN0.le,
      div_le_div_of_nonneg_right (add_le_add_left ih_tail.2 _) hN0.le⟩

/-- Upper bound on the Hausdorff dimension of `ifsAttractorSet N`:
$\dim_H(\Lambda_N) \le \frac{\log (N - 2)}{\log N}$ for $N \ge 4$. -/
lemma dimH_ifsAttractorSet_le {N : ℕ} (hN : 4 ≤ N) :
    dimH (ifsAttractorSet N) ≤ ENNReal.ofReal (Real.log ((N - 2 : ℕ) : ℝ) / Real.log N) := by
  let s : ℝ := Real.log ((N - 2 : ℕ) : ℝ) / Real.log N
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hN2_ge : (2 : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ N - 2)
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  have hs0 : 0 ≤ s := div_nonneg (Real.log_nonneg (by linarith)) hlogN.le
  have hrpow : ((N : ℝ)⁻¹) ^ s = (((N - 2 : ℕ) : ℝ))⁻¹ := by
    rw [Real.rpow_def_of_pos (inv_pos.mpr hN0), Real.log_inv, neg_mul,
      show Real.log N * s = Real.log ((N - 2 : ℕ) : ℝ) from mul_div_cancel₀ _ hlogN.ne',
      Real.exp_neg, Real.exp_log (by linarith)]
  let extSeq : ∀ n : ℕ, (Fin n → Fin (N - 2)) → ℕ → Fin (N - 2) := fun n w k ↦
    if h : k < n then w ⟨k, h⟩ else ⟨0, by omega⟩
  let r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ((N : ℝ)⁻¹ ^ n)
  let t : ∀ n : ℕ, (Fin n → Fin (N - 2)) → Set ℝ := fun n w ↦
    Set.Icc (Dynamics.ifsEval (ifsMap N) n (extSeq n w) 0)
      (Dynamics.ifsEval (ifsMap N) n (extSeq n w) 1)
  have hslope : ∀ i u v, ifsMap N i u - ifsMap N i v = (N : ℝ)⁻¹ * (u - v) := fun i u v ↦ by
    simp only [ifsMap_apply]; ring
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hN1))
  refine Dynamics.dimH_le_of_forall_ediam_le_tsum (X := ℝ) hs0 hr t (M := 1) (by norm_num) ?_ ?_ ?_
  · intro n w
    have hsub := Dynamics.ifsEval_sub hslope n (extSeq n w) 1 0
    rw [sub_zero, mul_one] at hsub
    rw [Real.ediam_Icc, hsub]
  · intro n x hx
    rw [mem_ifsAttractorSet_iff] at hx
    obtain ⟨α, rfl⟩ := hx
    rw [Set.mem_iUnion]
    let w : Fin n → Fin (N - 2) := fun k ↦ α k.1
    refine ⟨w, ?_⟩
    have hmem := ifsCodingMap_mem_ifsEval_Icc hN α n
    have hcongr0 := Dynamics.ifsEval_congr (ifsMap N) (n := n)
      (α := α) (β := extSeq n w) (fun k hk ↦ by simp [extSeq, w, hk]) 0
    have hcongr1 := Dynamics.ifsEval_congr (ifsMap N) (n := n)
      (α := α) (β := extSeq n w) (fun k hk ↦ by simp [extSeq, w, hk]) 1
    dsimp only [t]
    rwa [← hcongr0, ← hcongr1]
  · intro n
    have hediam : ∀ w : Fin n → Fin (N - 2),
        Metric.ediam (t n w) ^ s = (((N - 2 : ℕ) : ℝ≥0∞)⁻¹) ^ n := fun w ↦ by
      have hsub := Dynamics.ifsEval_sub hslope n (extSeq n w) 1 0
      rw [sub_zero, mul_one] at hsub
      rw [Real.ediam_Icc, hsub, ENNReal.ofReal_rpow_of_pos (pow_pos (inv_pos.mpr hN0) n),
        ← Real.rpow_natCast ((N : ℝ)⁻¹) n, ← Real.rpow_mul (by positivity), mul_comm (n : ℝ) s,
        Real.rpow_mul (by positivity), hrpow, Real.rpow_natCast,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by linarith),
        ENNReal.ofReal_natCast]
    have hsum_eq : ∑' w : Fin n → Fin (N - 2), Metric.ediam (t n w) ^ s =
        ∑' _ : Fin n → Fin (N - 2), (((N - 2 : ℕ) : ℝ≥0∞)⁻¹) ^ n :=
      tsum_congr hediam
    rw [hsum_eq, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Fintype.card_fin, Nat.cast_pow, ← mul_pow]
    have hm : ((N - 2 : ℕ) : ℝ≥0∞) * (((N - 2 : ℕ) : ℝ≥0∞)⁻¹) = 1 :=
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)
    rw [hm, one_pow]

/-- Nested-interval identification of `ifsCodingMap N α` on `[c₀, c₁] = [1/(N-1), (N-2)/(N-1)]`. -/
private lemma ifsCodingMap_mem_ifsEval_subIcc {N : ℕ} (hN : 4 ≤ N) (α : ℕ → Fin (N - 2)) (n : ℕ) :
    ifsCodingMap N α ∈
      Set.Icc (Dynamics.ifsEval (ifsMap N) n α (1 / ((N : ℝ) - 1)))
        (Dynamics.ifsEval (ifsMap N) n α (((N : ℝ) - 2) / ((N : ℝ) - 1))) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hNsub0 : 0 < (N : ℝ) - 1 := sub_pos.mpr hN1
  have hmem_zero : ∀ β : ℕ → Fin (N - 2),
      ifsCodingMap N β ∈ Set.Icc (1 / ((N : ℝ) - 1)) (((N : ℝ) - 2) / ((N : ℝ) - 1)) := fun β ↦ by
    have hs := summable_u_div_pow (u := fun k ↦ (β k).1 + 1) (K := N - 2)
      (fun k ↦ by have := (β k).isLt; omega) hN1
    have hlow : 1 / ((N : ℝ) - 1) ≤ ifsCodingMap N β := by
      rw [ifsCodingMap_apply, ← tsum_const_div_pow_succ (1 : ℝ) hN1]
      refine (summable_const_div_pow_succ 1 hN1).tsum_le_tsum (fun k ↦ ?_) hs
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hN0.le _)
      exact_mod_cast (Nat.succ_pos (β k).1)
    have hup : ifsCodingMap N β ≤ ((N : ℝ) - 2) / ((N : ℝ) - 1) := by
      rw [ifsCodingMap_apply, ← tsum_const_div_pow_succ ((N : ℝ) - 2) hN1]
      refine hs.tsum_le_tsum (fun k ↦ ?_) (summable_const_div_pow_succ _ hN1)
      refine div_le_div_of_nonneg_right ?_ (pow_nonneg hN0.le _)
      have hlt : (β k).1 + 1 ≤ N - 2 := by have := (β k).isLt; omega
      have hcast : (((β k).1 + 1 : ℕ) : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast hlt
      rwa [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_two] at hcast
    exact ⟨hlow, hup⟩
  induction n generalizing α with
  | zero => simpa only [Dynamics.ifsEval_zero] using hmem_zero α
  | succ n ih =>
    have ih_tail := ih (fun k ↦ α (k + 1))
    rw [Dynamics.ifsEval_succ_left, Dynamics.ifsEval_succ_left, ifsCodingMap_step (by omega) α,
      ifsMap_apply, ifsMap_apply, ifsMap_apply]
    exact ⟨div_le_div_of_nonneg_right (add_le_add_left ih_tail.1 _) hN0.le,
      div_le_div_of_nonneg_right (add_le_add_left ih_tail.2 _) hN0.le⟩

/-- Exact Hausdorff dimension of the homogeneous IFS attractor $\Lambda_N$:
$\dim_H(\Lambda_N) = \frac{\log (N - 2)}{\log N}$ for $N \ge 4$. -/
theorem dimH_ifsAttractorSet {N : ℕ} (hN : 4 ≤ N) :
    dimH (ifsAttractorSet N) = ENNReal.ofReal (Real.log ((N - 2 : ℕ) : ℝ) / Real.log N) := by
  refine le_antisymm (dimH_ifsAttractorSet_le hN) ?_
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hNsub0 : 0 < (N : ℝ) - 1 := sub_pos.mpr hN1
  let c₀ : ℝ := 1 / ((N : ℝ) - 1)
  let c₁ : ℝ := ((N : ℝ) - 2) / ((N : ℝ) - 1)
  let s₀ : ℝ := c₁ - c₀
  have hs₀ : s₀ ≠ 0 := by
    have : s₀ = ((N : ℝ) - 3) / ((N : ℝ) - 1) := by dsimp only [s₀, c₀, c₁]; ring
    rw [this]; exact (div_pos (by linarith) hNsub0).ne'
  let T : Fin (N - 2) → ℝ → ℝ := fun i u ↦ (ifsMap N i (c₀ + s₀ * u) - c₀) / s₀
  have hconj : ∀ (n : ℕ) (α : ℕ → Fin (N - 2)) (x : ℝ),
      Dynamics.ifsEval (ifsMap N) n α (c₀ + s₀ * x) = c₀ + s₀ * Dynamics.ifsEval T n α x := by
    intro n α x
    induction n generalizing α with
    | zero => simp
    | succ n ih =>
      rw [Dynamics.ifsEval_succ_left, Dynamics.ifsEval_succ_left, ih (fun k ↦ α (k + 1))]
      dsimp only [T]
      field_simp [hs₀]
      ring
  have hlog_eq : Real.log ((N - 2 : ℕ) : ℝ) / Real.log N =
      -Real.log ((N - 2 : ℕ) : ℝ) / Real.log (N : ℝ)⁻¹ := by
    rw [Real.log_inv, div_neg, neg_div]
    ring
  rw [hlog_eq]
  refine Dynamics.le_dimH_of_affine_ifs_add_mul (N := N - 2) (by omega) (inv_pos.mpr hN0)
    (inv_lt_one_of_one_lt₀ hN1) (T := T) ?_ ?_ ?_ ?_ c₀ hs₀ ?_
  · intro i u v
    dsimp only [T]
    simp only [ifsMap_apply]
    field_simp [hs₀]
    ring
  · intro i
    have hs₀_pos : 0 < s₀ := by
      have : s₀ = ((N : ℝ) - 3) / ((N : ℝ) - 1) := by dsimp only [s₀, c₀, c₁]; ring
      rw [this]; exact div_pos (by linarith) hNsub0
    dsimp only [T, ifsMap_apply]
    rw [mul_zero, add_zero, le_div_iff₀ hs₀_pos, zero_mul, sub_nonneg, le_div_iff₀ hN0]
    have hc₀_id : c₀ * (N : ℝ) = c₀ + 1 := by
      dsimp only [c₀]; field_simp [hNsub0.ne']; ring
    have hi1 : (1 : ℝ) ≤ ((i.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos i.1)
    linarith
  · intro i
    have hs₀_pos : 0 < s₀ := by
      have : s₀ = ((N : ℝ) - 3) / ((N : ℝ) - 1) := by dsimp only [s₀, c₀, c₁]; ring
      rw [this]; exact div_pos (by linarith) hNsub0
    dsimp only [T, ifsMap_apply, s₀]
    rw [mul_one, add_sub_cancel, div_le_one hs₀_pos, sub_le_sub_iff_right, div_le_iff₀ hN0]
    have hc₁_id : c₁ * (N : ℝ) = c₁ + ((N : ℝ) - 2) := by
      dsimp only [c₁]; field_simp [hNsub0.ne']; ring
    have hiN : ((i.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) - 2 := by
      have : i.1 + 1 ≤ N - 2 := by have := i.isLt; omega
      have hcast : ((i.1 + 1 : ℕ) : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_two] at hcast
    linarith
  · intro i j hij
    have hs₀_pos : 0 < s₀ := by
      have : s₀ = ((N : ℝ) - 3) / ((N : ℝ) - 1) := by dsimp only [s₀, c₀, c₁]; ring
      rw [this]; exact div_pos (by linarith) hNsub0
    have hgap : c₁ < c₀ + 1 := by
      have : c₀ + 1 - c₁ = 2 / ((N : ℝ) - 1) := by
        dsimp only [c₀, c₁]; field_simp [hNsub0.ne']; ring
      linarith [div_pos (by norm_num : (0 : ℝ) < 2) hNsub0]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · left
      dsimp only [T, ifsMap_apply, s₀]
      rw [mul_one, mul_zero, add_sub_cancel, add_zero, div_lt_div_iff_of_pos_right hs₀_pos,
        sub_lt_sub_iff_right]
      refine div_lt_div_of_pos_right ?_ hN0
      have hij' : ((i.1 + 1 : ℕ) : ℝ) + 1 ≤ ((j.1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.succ_lt_succ hlt)
      linarith
    · right
      dsimp only [T, ifsMap_apply, s₀]
      rw [mul_one, mul_zero, add_sub_cancel, add_zero, div_lt_div_iff_of_pos_right hs₀_pos,
        sub_lt_sub_iff_right]
      refine div_lt_div_of_pos_right ?_ hN0
      have hji' : ((j.1 + 1 : ℕ) : ℝ) + 1 ≤ ((i.1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.succ_lt_succ hgt)
      linarith
  · intro α x hx
    rw [mem_ifsAttractorSet_iff]
    refine ⟨α, ?_⟩
    have hmem_α := fun n ↦ ifsCodingMap_mem_ifsEval_subIcc hN α n
    have hdiam : ∀ n : ℕ,
        Dynamics.ifsEval (ifsMap N) n α c₁ - Dynamics.ifsEval (ifsMap N) n α c₀ =
          (N : ℝ)⁻¹ ^ n * s₀ := fun n ↦
      Dynamics.ifsEval_sub (T := ifsMap N) (r := (N : ℝ)⁻¹)
        (fun i u v ↦ by simp only [ifsMap_apply]; ring) n α c₁ c₀
    have hx_mem : ∀ n : ℕ,
        c₀ + s₀ * x ∈ Set.Icc (Dynamics.ifsEval (ifsMap N) n α c₀)
          (Dynamics.ifsEval (ifsMap N) n α c₁) := fun n ↦ by
      have hs₀_pos : 0 ≤ s₀ := by
        have : s₀ = ((N : ℝ) - 3) / ((N : ℝ) - 1) := by dsimp only [s₀, c₀, c₁]; ring
        rw [this]; exact div_nonneg (by linarith) hNsub0.le
      have hxn := hx n
      have h0 : Dynamics.ifsEval (ifsMap N) n α c₀ = c₀ + s₀ * Dynamics.ifsEval T n α 0 := by
        rw [← hconj n α 0]; ring_nf
      have h1 : Dynamics.ifsEval (ifsMap N) n α c₁ = c₀ + s₀ * Dynamics.ifsEval T n α 1 := by
        rw [← hconj n α 1]; dsimp only [s₀]; ring_nf
      rw [h0, h1]
      exact ⟨add_le_add_right (mul_le_mul_of_nonneg_left hxn.1 hs₀_pos) c₀,
        add_le_add_right (mul_le_mul_of_nonneg_left hxn.2 hs₀_pos) c₀⟩
    have hle : ∀ n : ℕ, |ifsCodingMap N α - (c₀ + s₀ * x)| ≤ (N : ℝ)⁻¹ ^ n * s₀ := fun n ↦ by
      have ha := hmem_α n
      have hb := hx_mem n
      rw [abs_le]
      exact ⟨by linarith [ha.1, hb.2, hdiam n], by linarith [ha.2, hb.1, hdiam n]⟩
    have htend : Tendsto (fun n : ℕ ↦ (N : ℝ)⁻¹ ^ n * s₀) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (inv_lt_one_of_one_lt₀ hN1)).mul_const s₀
    have hzero : |ifsCodingMap N α - (c₀ + s₀ * x)| ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hle)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

end HomogeneousIFSAttractor

end Papers.arxiv_2403_14230
