module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "An optimal
   method for high order mixed derivatives of bivariate functions", arXiv:2407.03327,
   https://arxiv.org/abs/2407.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_03327/README.md.
-/

public import Papers.arxiv_2407_03327.Defs
public import Papers.arxiv_2407_03327.SeriesBounds

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Bridge Between Orthonormal Legendre Derivative Infrastructure and Bivariate Function Spaces

Bridges `orthonormalLegendrePoly` (`LegendreDeriv.lean`) with `legendreOrthonormalPoly`,
`tensorLegendreDerivL2`, `tensorLegendreDerivC`, `mixedDerivL2`, `mixedDerivC`, and
`hyperbolicCross` (`Defs.lean`), providing exact Parseval/Bessel norms, Müller derivative
expansions in $L_2(Q)$ and $C(Q)$, Hölder-conjugate bounds, and finite-sum / infinite-series
summability infrastructure for Sections 2–4.

## Main declarations

* `Papers.arxiv_2407_03327.orthonormalLegendrePoly_eq_legendreOrthonormalPoly`,
  `Papers.arxiv_2407_03327.legendreDerivFun_eq_eval_iterate_derivative`,
  `Papers.arxiv_2407_03327.legendreDerivFun_eq_sum`,
  `Papers.arxiv_2407_03327.abs_legendreDerivFun_le_eval_one`,
  `Papers.arxiv_2407_03327.tensorLegendreDerivL2_eq_sum`,
  `Papers.arxiv_2407_03327.norm_sq_sum_tensorLegendreDerivL2`.
* `Papers.arxiv_2407_03327.hyperbolicCross_eq_hyperbolicCrossFinset`,
  `Papers.arxiv_2407_03327.card_hyperbolicCross_le`,
  `Papers.arxiv_2407_03327.card_hyperbolicCross_ge`.
* `Papers.arxiv_2407_03327.holder_finset_sum_le`,
  `Papers.arxiv_2407_03327.holder_finset_sum_rpow_le`,
  `Papers.arxiv_2407_03327.norm_sum_lp_le`.

## Source correspondence

* `Cmam_Ver4_ForArxiv.tex` (`arXiv:2407.03327v1`), Section 2
  (eqs. `(2.1)`, `(2.6)`–`(2.9)`), Section 3, and Section 4.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial
open scoped ENNReal Nat

namespace Papers.arxiv_2407_03327

/-- Exact definitional identification between `orthonormalLegendrePoly` (`LegendreDeriv.lean`)
and `legendreOrthonormalPoly` (`Defs.lean`). -/
theorem orthonormalLegendrePoly_eq_legendreOrthonormalPoly (k : ℕ) :
    orthonormalLegendrePoly k = legendreOrthonormalPoly k := rfl

/-- Identification of `legendreDerivFun r k t` with evaluating `derivative^[r]` on
`orthonormalLegendrePoly k`. -/
theorem legendreDerivFun_eq_eval_iterate_derivative (r k : ℕ) (t : ℝ) :
    legendreDerivFun r k t = (derivative^[r] (orthonormalLegendrePoly k)).eval t := rfl

/-- Pointwise evaluation of `tensorLegendreDerivC r k j` in terms of `orthonormalLegendrePoly`. -/
theorem tensorLegendreDerivC_apply_eq (r k j : ℕ) (q : UnitSquare) :
    tensorLegendreDerivC r k j q =
      (derivative^[r] (orthonormalLegendrePoly k)).eval q.1.1 *
        (derivative^[r] (orthonormalLegendrePoly j)).eval q.2.1 := rfl

private lemma eval_sum_poly {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  simpa only [coe_evalRingHom] using map_sum (evalRingHom x) f s

/-- Expanded formula for `legendreDerivFun r k t` ($r \ge 1$) via `chainFactor`. -/
theorem legendreDerivFun_eq_sum {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (t : ℝ) :
    legendreDerivFun r k t =
      ∑ l ∈ Finset.range (k + 1 - r),
        ((2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
          chainFactor r l k) * (legendreOrthonormalPoly l).eval t := by
  rw [legendreDerivFun_eq_eval_iterate_derivative,
    iterate_derivative_orthonormalLegendrePoly hr k, eval_sum_poly]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [eval_mul, eval_C, orthonormalLegendrePoly_eq_legendreOrthonormalPoly]

/-- Expanded formula over `Finset.range k` for `legendreDerivFun r k t` ($r \ge 1$). -/
theorem legendreDerivFun_eq_sum_range {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (t : ℝ) :
    legendreDerivFun r k t =
      ∑ l ∈ Finset.range k,
        ((2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
          chainFactor r l k) * (legendreOrthonormalPoly l).eval t := by
  rw [legendreDerivFun_eq_eval_iterate_derivative,
    iterate_derivative_orthonormalLegendrePoly_range hr k, eval_sum_poly]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [eval_mul, eval_C, orthonormalLegendrePoly_eq_legendreOrthonormalPoly]

/-- Every derivative `legendreDerivFun r k` ($r \ge 1$) attains its maximum modulus on `[-1, 1]`
at the right endpoint `t = 1`. -/
theorem abs_legendreDerivFun_le_eval_one {r : ℕ} (hr : 1 ≤ r) (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |legendreDerivFun r k t| ≤ (derivative^[r] (orthonormalLegendrePoly k)).eval 1 :=
  abs_iterate_derivative_orthonormalLegendrePoly_eval_le_one hr k ht

/-- Expansion of `tensorLegendreDerivC r k j` ($r \ge 1$) in the orthonormal Legendre basis. -/
theorem tensorLegendreDerivC_eq_sum {r : ℕ} (hr : 1 ≤ r) (k j : ℕ) :
    tensorLegendreDerivC r k j =
      ∑ l ∈ Finset.range (k + 1 - r), ∑ m ∈ Finset.range (j + 1 - r),
        ((4 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) *
          Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
          chainFactor2D r l m k j) •
        (⟨fun q : UnitSquare ↦
          (legendreOrthonormalPoly l).eval q.1.1 * (legendreOrthonormalPoly m).eval q.2.1,
          ((legendreOrthonormalPoly l).continuous.comp
              (continuous_subtype_val.comp continuous_fst)).mul
            ((legendreOrthonormalPoly m).continuous.comp
              (continuous_subtype_val.comp continuous_snd))⟩ : ContSquare) := by
  ext q
  rw [tensorLegendreDerivC_apply]
  simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
    smul_eq_mul, ContinuousMap.coe_mk]
  rw [legendreDerivFun_eq_sum hr k q.1.1, legendreDerivFun_eq_sum hr j q.2.1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [chainFactor2D_def, show (4 : ℝ) ^ r = (2 : ℝ) ^ r * (2 : ℝ) ^ r by
    rw [← mul_pow]; norm_num]
  ring

/-- Expansion of `tensorLegendreDerivL2 r k j` ($r \ge 1$) in `tensorLegendreHilbertBasis`. -/
theorem tensorLegendreDerivL2_eq_sum {r : ℕ} (hr : 1 ≤ r) (k j : ℕ) :
    tensorLegendreDerivL2 r k j =
      ∑ l ∈ Finset.range (k + 1 - r), ∑ m ∈ Finset.range (j + 1 - r),
        ((4 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((j : ℝ) + 1 / 2) *
          Real.sqrt ((l : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) *
          chainFactor2D r l m k j) • tensorLegendreHilbertBasis (l, m) := by
  rw [tensorLegendreDerivL2_def, tensorLegendreDerivC_eq_sum hr k j]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1; rw [Lp.ext_iff]
  exact (coeFn_contToL2 _).trans (coeFn_tensorLegendreHilbertBasis l m).symm

/-- Exact $L_2(Q)$ Parseval norm-squared identity for any finite linear combination of
`tensorLegendreHilbertBasis` elements. -/
theorem norm_sq_sum_tensorLegendreHilbertBasis (S : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℝ) :
    ‖∑ lm ∈ S, c lm • tensorLegendreHilbertBasis lm‖ ^ 2 = ∑ lm ∈ S, (c lm) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right,
    orthonormal_iff_ite.mp tensorLegendreHilbertBasis.orthonormal]
  refine Finset.sum_congr rfl fun lm hlm ↦ ?_
  rw [Finset.sum_eq_single lm (fun lm' _ hne ↦ by simp [Ne.symm hne])
    (fun hnot ↦ absurd hlm hnot)]
  simp [sq]

/-- Exact $L_2(Q)$ Parseval norm-squared identity for a finite linear combination of
`tensorLegendreDerivL2 r k j` ($r \ge 1$) over `Ω : Finset (ℕ × ℕ)`,
expanded via `chainFactor2D`. -/
theorem norm_sq_sum_tensorLegendreDerivL2 {r : ℕ} (hr : 1 ≤ r) (Ω : Finset (ℕ × ℕ))
    (a : ℕ × ℕ → ℝ) (N : ℕ)
    (hbound : ∀ kj ∈ Ω, kj.1 + 1 - r ≤ N ∧ kj.2 + 1 - r ≤ N) :
    ‖∑ kj ∈ Ω, a kj • tensorLegendreDerivL2 r kj.1 kj.2‖ ^ 2 =
      (4 : ℝ) ^ (2 * r) * ∑ l ∈ Finset.range N, ∑ m ∈ Finset.range N,
        ((l : ℝ) + 1 / 2) * ((m : ℝ) + 1 / 2) *
          (∑ kj ∈ Ω, a kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
            Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r l m kj.1 kj.2) ^ 2 := by
  have hexp : ∑ kj ∈ Ω, a kj • tensorLegendreDerivL2 r kj.1 kj.2 =
      ∑ lm ∈ Finset.range N ×ˢ Finset.range N,
        ((4 : ℝ) ^ r * Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
          ∑ kj ∈ Ω, a kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) *
            Real.sqrt ((kj.2 : ℝ) + 1 / 2) * chainFactor2D r lm.1 lm.2 kj.1 kj.2) •
          tensorLegendreHilbertBasis lm := by
    have hterm : ∀ kj ∈ Ω, a kj • tensorLegendreDerivL2 r kj.1 kj.2 =
        ∑ lm ∈ Finset.range N ×ˢ Finset.range N,
          ((4 : ℝ) ^ r * Real.sqrt ((lm.1 : ℝ) + 1 / 2) * Real.sqrt ((lm.2 : ℝ) + 1 / 2) *
            (a kj * Real.sqrt ((kj.1 : ℝ) + 1 / 2) * Real.sqrt ((kj.2 : ℝ) + 1 / 2) *
              chainFactor2D r lm.1 lm.2 kj.1 kj.2)) •
            tensorLegendreHilbertBasis lm := by
      intro kj hkj
      obtain ⟨hkN, hjN⟩ := hbound kj hkj
      rw [tensorLegendreDerivL2_eq_sum hr kj.1 kj.2, Finset.smul_sum]
      simp_rw [Finset.smul_sum]
      rw [← Finset.sum_product']
      have hsub : Finset.range (kj.1 + 1 - r) ×ˢ Finset.range (kj.2 + 1 - r) ⊆
          Finset.range N ×ˢ Finset.range N :=
        Finset.product_subset_product (Finset.range_mono hkN) (Finset.range_mono hjN)
      rw [← Finset.sum_subset hsub fun lm _ hnot ↦ ?_]
      · refine Finset.sum_congr rfl fun lm _ ↦ ?_
        rw [smul_smul]; congr 1; ring
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or] at hnot
        have hzero : chainFactor2D r lm.1 lm.2 kj.1 kj.2 = 0 := by
          rw [chainFactor2D_def]
          rcases hnot with h1 | h2
          · rw [chainFactor_eq_zero_of_lt (by omega : kj.1 < lm.1 + r), zero_mul]
          · rw [chainFactor_eq_zero_of_lt (by omega : kj.2 < lm.2 + r), mul_zero]
        rw [hzero, mul_zero, mul_zero, zero_smul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun lm _ ↦ ?_
    rw [← Finset.sum_smul]; congr 1; rw [Finset.mul_sum]
  rw [hexp, norm_sq_sum_tensorLegendreHilbertBasis, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    show ((4 : ℝ) ^ r) ^ 2 = (4 : ℝ) ^ (2 * r) by rw [← pow_mul, mul_comm r 2]]
  ring

/-- Equality between `hyperbolicCross r n` (`Defs.lean`) and `hyperbolicCrossFinset r n`
(`SeriesBounds.lean`). -/
theorem hyperbolicCross_eq_hyperbolicCrossFinset (r n : ℕ) :
    hyperbolicCross r n = hyperbolicCrossFinset r n := rfl

/-- Cardinality upper bound for `hyperbolicCross r n`: for $r \ge 1$ and $n \ge 2$,
$\mathrm{card}(\Gamma_n) \le 3 r n \ln n$. -/
theorem card_hyperbolicCross_le {r n : ℕ} (hr : 1 ≤ r) (hn : 2 ≤ n) :
    ((hyperbolicCross r n).card : ℝ) ≤ 3 * (r : ℝ) * (n : ℝ) * Real.log (n : ℝ) :=
  card_hyperbolicCrossFinset_le hr hn

/-- Cardinality lower bound for `hyperbolicCross r n`: for $r \ge 1$ and $n \ge 4 r^2$,
$\mathrm{card}(\Gamma_n) \ge \frac{r}{4} n \ln n$. -/
theorem card_hyperbolicCross_ge {r n : ℕ} (hr : 1 ≤ r) (hn : 4 * r ^ 2 ≤ n) :
    ((r : ℝ) / 4) * (n : ℝ) * Real.log (n : ℝ) ≤ ((hyperbolicCross r n).card : ℝ) :=
  card_hyperbolicCrossFinset_ge hr hn

/-- Finite Hölder inequality for nonnegative real functions `f g : ι → ℝ` with conjugate
exponents `1 < p` and `q = p / (p - 1)`. -/
theorem holder_finset_sum_le {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (hg : ∀ i ∈ S, 0 ≤ g i) {p : ℝ} (hp : 1 < p) :
    ∑ i ∈ S, f i * g i ≤
      (∑ i ∈ S, f i ^ p) ^ (1 / p) * (∑ i ∈ S, g i ^ (p / (p - 1))) ^ ((p - 1) / p) := by
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
    have hne1 : p - 1 ≠ 0 := by linarith
    have hne0 : p ≠ 0 := by linarith
    dsimp [q]; field_simp [hne1, hne0]; ring
  have h1q : 1 / q = (p - 1) / p := by
    have hne : p ≠ 0 := by linarith
    dsimp [q]; field_simp [hne]
  rw [← h1q]
  have hle := Real.inner_le_Lp_mul_Lq S f g hpq
  have hrhs1 : ∑ i ∈ S, |f i| ^ p = ∑ i ∈ S, f i ^ p :=
    Finset.sum_congr rfl fun i hi ↦ by rw [abs_of_nonneg (hf i hi)]
  have hrhs2 : ∑ i ∈ S, |g i| ^ q = ∑ i ∈ S, g i ^ q :=
    Finset.sum_congr rfl fun i hi ↦ by rw [abs_of_nonneg (hg i hi)]
  rw [hrhs1, hrhs2] at hle
  exact hle

/-- Hölder inequality in $\ell_1$ form (`s = 1`, conjugate exponent `∞`) for nonnegative `f g`. -/
theorem holder_finset_sum_le_one {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) {M : ℝ} (hgM : ∀ i ∈ S, g i ≤ M) :
    ∑ i ∈ S, f i * g i ≤ (∑ i ∈ S, f i) * M := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hgM i hi) (hf i hi)

/-- Pointwise bound on $|x kj|$ by `ellPNorm p x` whenever `Memℓp x p` and `p ≠ 0` hold. -/
theorem abs_le_ellPNorm_of_memℓp {p : ℝ≥0∞} (hp0 : p ≠ 0) {x : ℕ × ℕ → ℝ} (hx : Memℓp x p)
    (kj : ℕ × ℕ) : |x kj| ≤ ellPNorm p x := by
  rw [ellPNorm_eq_norm hx]
  exact (lp.norm_apply_le_norm (f := (⟨x, hx⟩ : lp (fun _ : ℕ × ℕ ↦ ℝ) p))
    hp0 kj).trans_eq' (Real.norm_eq_abs _).symm

/-- Finite $\ell_p$ norm bound: for $1 \le p < \infty$ and `Memℓp x p`, the finite $p$-th power
sum over any `S : Finset (ℕ × ℕ)` is at most `(ellPNorm p x) ^ p.toReal`. -/
theorem sum_abs_rpow_le_ellPNorm_rpow {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpinf : p ≠ ⊤)
    {x : ℕ × ℕ → ℝ} (hx : Memℓp x p) (S : Finset (ℕ × ℕ)) :
    ∑ kj ∈ S, |x kj| ^ p.toReal ≤ ellPNorm p x ^ p.toReal := by
  have hppos : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp1).ne' hpinf
  have hsum : Summable fun kj : ℕ × ℕ ↦ |x kj| ^ p.toReal := by
    have h := (lp.memℓp (⟨x, hx⟩ : lp (fun _ : ℕ × ℕ ↦ ℝ) p)).summable hppos
    simpa [Real.norm_eq_abs] using h
  have hle_tsum : ∑ kj ∈ S, |x kj| ^ p.toReal ≤ ∑' kj : ℕ × ℕ, |x kj| ^ p.toReal :=
    hsum.sum_le_tsum S fun kj _ ↦ by positivity
  refine hle_tsum.trans_eq ?_
  rw [ellPNorm_toReal_eq_rpow_tsum hppos hx,
    ← Real.rpow_mul (tsum_nonneg fun kj ↦ by positivity), one_div_mul_cancel hppos.ne',
    Real.rpow_one]

/-- Finite $\ell_p$ norm bound in `rpow (1 / p.toReal)` form for $1 \le p < \infty$. -/
theorem sum_abs_rpow_one_div_le_ellPNorm {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpinf : p ≠ ⊤)
    {x : ℕ × ℕ → ℝ} (hx : Memℓp x p) (S : Finset (ℕ × ℕ)) :
    (∑ kj ∈ S, |x kj| ^ p.toReal) ^ (1 / p.toReal) ≤ ellPNorm p x := by
  have hppos : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp1).ne' hpinf
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun kj _ ↦ by positivity)
    (sum_abs_rpow_le_ellPNorm_rpow hp1 hpinf hx S) (by positivity : 0 ≤ 1 / p.toReal)).trans_eq ?_
  rw [← Real.rpow_mul (ellPNorm_nonneg p x), mul_one_div_cancel hppos.ne', Real.rpow_one]

/-- If `IsDeltaPerturbation p δ f fDelta` holds with `1 ≤ p`, then for any `S : Finset (ℕ × ℕ)`
and nonnegative weight `w : ℕ × ℕ → ℝ`, we obtain an explicit uniform Hölder bound against `δ`:
- for `p = ⊤`, `∑ kj ∈ S, |ξ kj| * w kj ≤ δ * ∑ kj ∈ S, w kj`;
- for `p = 1`, `∑ kj ∈ S, |ξ kj| * w kj ≤ δ * M` whenever `w kj ≤ M` on `S`;
- for `1 < p < ⊤`, `∑ kj ∈ S, |ξ kj| * w kj ≤ δ * (∑ kj ∈ S, w kj ^ q) ^ (1 / q)`. -/
theorem sum_perturbation_mul_le_cases {p : ℝ≥0∞} (hp1 : 1 ≤ p) {δ : ℝ}
    {f : L2Square} {fDelta : ℕ × ℕ → ℝ} (hpert : IsDeltaPerturbation p δ f fDelta)
    (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (hw : ∀ kj ∈ S, 0 ≤ w kj) :
    let ξ : ℕ × ℕ → ℝ := fun kj ↦ fourierLegendreCoeff f kj.1 kj.2 - fDelta kj
    (p = ⊤ → ∑ kj ∈ S, |ξ kj| * w kj ≤ δ * ∑ kj ∈ S, w kj) ∧
      (p = 1 → ∀ M : ℝ, (∀ kj ∈ S, w kj ≤ M) → 0 ≤ M →
        ∑ kj ∈ S, |ξ kj| * w kj ≤ δ * M) ∧
      (p ≠ 1 → p ≠ ⊤ →
        ∑ kj ∈ S, |ξ kj| * w kj ≤
          δ * (∑ kj ∈ S, w kj ^ (p.toReal / (p.toReal - 1))) ^ ((p.toReal - 1) / p.toReal)) := by
  intro ξ
  have hmem : Memℓp ξ p := hpert.1
  have hδ : 0 ≤ δ := nonneg_of_isDeltaPerturbation hpert
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  refine ⟨?_, ?_, ?_⟩
  · intro hpT
    subst hpT
    calc ∑ kj ∈ S, |ξ kj| * w kj
        ≤ ∑ kj ∈ S, δ * w kj :=
          Finset.sum_le_sum fun kj hkj ↦
            mul_le_mul_of_nonneg_right
              ((abs_le_ellPNorm_of_memℓp ENNReal.top_ne_zero hmem kj).trans hpert.2) (hw kj hkj)
      _ = δ * ∑ kj ∈ S, w kj := (Finset.mul_sum _ _ _).symm
  · intro hp1 M hM hM0
    subst hp1
    have h1 := holder_finset_sum_le_one S (fun kj ↦ |ξ kj|) w (fun _ _ ↦ abs_nonneg _) hM
    have hsum1 : ∑ kj ∈ S, |ξ kj| ≤ δ := by
      have hs := sum_abs_rpow_one_div_le_ellPNorm le_rfl ENNReal.one_ne_top hmem S
      simp only [ENNReal.toReal_one, Real.rpow_one, div_one] at hs
      exact hs.trans hpert.2
    exact h1.trans (mul_le_mul_of_nonneg_right hsum1 hM0)
  · intro hpne1 hpneT
    have hp_gt : 1 < p.toReal := by
      have h1lt : 1 < p := lt_of_le_of_ne hp1 hpne1.symm
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpneT).mpr h1lt
    have hhold := holder_finset_sum_le S (fun kj ↦ |ξ kj|) w
      (fun _ _ ↦ abs_nonneg _) hw hp_gt
    have hnorm := (sum_abs_rpow_one_div_le_ellPNorm hp1 hpneT hmem S).trans hpert.2
    have hnn_sum : 0 ≤ (∑ kj ∈ S, w kj ^ (p.toReal / (p.toReal - 1))) ^
        ((p.toReal - 1) / p.toReal) :=
      Real.rpow_nonneg (Finset.sum_nonneg fun kj hkj ↦
        Real.rpow_nonneg (hw kj hkj) _) _
    exact hhold.trans (mul_le_mul_of_nonneg_right hnorm hnn_sum)

/-- Discrete $s$-Hölder bound on smoothness series: for $1 < s < \infty$ and
`f ∈ InSmoothnessUnitBall s μ` with $0 \le w_{k,j}$,
$\sum_{(k,j) \in S} |\langle f, \varphi_{k,j} \rangle| w_{k,j} \le
  \bigl(\sum_{(k,j) \in S}
    (\underline{k \cdot j})^{-\mu s / (s - 1)} w_{k,j}^{s / (s - 1)}\bigr)^{(s-1)/s}$. -/
theorem sum_smoothness_mul_le_of_gt {s μ : ℝ} (hs : 1 < s) {f : L2Square}
    (hf : InSmoothnessUnitBall s μ f) (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ)
    (hw : ∀ kj ∈ S, 0 ≤ w kj) :
    ∑ kj ∈ S, |fourierLegendreCoeff f kj.1 kj.2| * w kj ≤
      (∑ kj ∈ S, (barNat (kj.1 * kj.2) ^ (-μ) * w kj) ^ (s / (s - 1))) ^ ((s - 1) / s) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hrew : ∀ kj : ℕ × ℕ,
      |fourierLegendreCoeff f kj.1 kj.2| * w kj =
        (barNat (kj.1 * kj.2) ^ μ * |fourierLegendreCoeff f kj.1 kj.2|) *
          (barNat (kj.1 * kj.2) ^ (-μ) * w kj) := by
    intro kj
    have hb := barNat_pos (kj.1 * kj.2)
    rw [Real.rpow_neg hb.le]
    have hne : barNat (kj.1 * kj.2) ^ μ ≠ 0 := (Real.rpow_pos_of_pos hb μ).ne'
    field_simp [hne]
  simp_rw [hrew]
  have hhold := holder_finset_sum_le S
    (fun kj ↦ barNat (kj.1 * kj.2) ^ μ * |fourierLegendreCoeff f kj.1 kj.2|)
    (fun kj ↦ barNat (kj.1 * kj.2) ^ (-μ) * w kj)
    (fun kj _ ↦ mul_nonneg (Real.rpow_nonneg (barNat_pos _).le _) (abs_nonneg _))
    (fun kj hkj ↦ mul_nonneg (Real.rpow_nonneg (barNat_pos _).le _) (hw kj hkj))
    hs
  have hball : (∑ kj ∈ S, (barNat (kj.1 * kj.2) ^ μ * |fourierLegendreCoeff f kj.1 kj.2|) ^ s) ^
      (1 / s) ≤ 1 := by
    have hterm : ∀ kj : ℕ × ℕ,
        (barNat (kj.1 * kj.2) ^ μ * |fourierLegendreCoeff f kj.1 kj.2|) ^ s =
          barNat (kj.1 * kj.2) ^ (s * μ) * |fourierLegendreCoeff f kj.1 kj.2| ^ s := by
      intro kj
      rw [Real.mul_rpow (Real.rpow_nonneg (barNat_pos _).le _) (abs_nonneg _),
        ← Real.rpow_mul (barNat_pos _).le, mul_comm μ s]
    simp_rw [hterm]
    have hsum_le_tsum : ∑ kj ∈ S,
        barNat (kj.1 * kj.2) ^ (s * μ) * |fourierLegendreCoeff f kj.1 kj.2| ^ s ≤
        ∑' kj : ℕ × ℕ,
          barNat (kj.1 * kj.2) ^ (s * μ) * |fourierLegendreCoeff f kj.1 kj.2| ^ s :=
      hf.1.sum_le_tsum S fun kj _ ↦
        mul_nonneg (Real.rpow_nonneg (barNat_pos _).le _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hsum_nn : 0 ≤ ∑ kj ∈ S,
        barNat (kj.1 * kj.2) ^ (s * μ) * |fourierLegendreCoeff f kj.1 kj.2| ^ s :=
      Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Real.rpow_nonneg (barNat_pos _).le _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hpow := Real.rpow_le_rpow hsum_nn hsum_le_tsum (by positivity : 0 ≤ 1 / s)
    rw [← smoothnessNorm_def s μ f] at hpow
    exact hpow.trans hf.2
  have hnn_rhs : 0 ≤ (∑ kj ∈ S, (barNat (kj.1 * kj.2) ^ (-μ) * w kj) ^ (s / (s - 1))) ^
      ((s - 1) / s) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun kj hkj ↦
      Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (barNat_pos _).le _) (hw kj hkj)) _) _
  calc
    ∑ kj ∈ S, (barNat (kj.1 * kj.2) ^ μ * |fourierLegendreCoeff f kj.1 kj.2|) *
        (barNat (kj.1 * kj.2) ^ (-μ) * w kj)
      ≤ (∑ kj ∈ S, (barNat (kj.1 * kj.2) ^ μ * |fourierLegendreCoeff f kj.1 kj.2|) ^ s) ^
          (1 / s) *
          (∑ kj ∈ S, (barNat (kj.1 * kj.2) ^ (-μ) * w kj) ^ (s / (s - 1))) ^ ((s - 1) / s) :=
        hhold
    _ ≤ 1 * (∑ kj ∈ S, (barNat (kj.1 * kj.2) ^ (-μ) * w kj) ^ (s / (s - 1))) ^ ((s - 1) / s) :=
        mul_le_mul_of_nonneg_right hball hnn_rhs
    _ = (∑ kj ∈ S, (barNat (kj.1 * kj.2) ^ (-μ) * w kj) ^ (s / (s - 1))) ^ ((s - 1) / s) :=
        one_mul _

/-- Discrete $s = 1$ smoothness bound: for `f ∈ InSmoothnessUnitBall 1 μ` and nonnegative `w`,
$\sum_{(k,j) \in S} |\langle f, \varphi_{k,j} \rangle| w_{k,j} \le M$ whenever
$(\underline{k \cdot j})^{-\mu} w_{k,j} \le M$ on `S` and `0 ≤ M`. -/
theorem sum_smoothness_mul_le_of_one {μ : ℝ} {f : L2Square}
    (hf : InSmoothnessUnitBall 1 μ f) (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hwM : ∀ kj ∈ S, barNat (kj.1 * kj.2) ^ (-μ) * w kj ≤ M) :
    ∑ kj ∈ S, |fourierLegendreCoeff f kj.1 kj.2| * w kj ≤ M := by
  have hrew : ∀ kj : ℕ × ℕ,
      |fourierLegendreCoeff f kj.1 kj.2| * w kj =
        (barNat (kj.1 * kj.2) ^ μ * |fourierLegendreCoeff f kj.1 kj.2|) *
          (barNat (kj.1 * kj.2) ^ (-μ) * w kj) := by
    intro kj
    have hb := barNat_pos (kj.1 * kj.2)
    rw [Real.rpow_neg hb.le]
    have hne : barNat (kj.1 * kj.2) ^ μ ≠ 0 := (Real.rpow_pos_of_pos hb μ).ne'
    field_simp [hne]
  simp_rw [hrew]
  have h1 := holder_finset_sum_le_one S
    (fun kj ↦ barNat (kj.1 * kj.2) ^ μ * |fourierLegendreCoeff f kj.1 kj.2|)
    (fun kj ↦ barNat (kj.1 * kj.2) ^ (-μ) * w kj)
    (fun kj _ ↦ mul_nonneg (Real.rpow_nonneg (barNat_pos _).le _) (abs_nonneg _))
    hwM
  have hball : ∑ kj ∈ S, barNat (kj.1 * kj.2) ^ μ * |fourierLegendreCoeff f kj.1 kj.2| ≤ 1 := by
    have hterm : ∀ kj : ℕ × ℕ,
        barNat (kj.1 * kj.2) ^ μ * |fourierLegendreCoeff f kj.1 kj.2| =
          barNat (kj.1 * kj.2) ^ (1 * μ) * |fourierLegendreCoeff f kj.1 kj.2| ^ (1 : ℝ) := by
      intro kj; rw [one_mul, Real.rpow_one]
    simp_rw [hterm]
    have hle : ∑ kj ∈ S,
        barNat (kj.1 * kj.2) ^ (1 * μ) * |fourierLegendreCoeff f kj.1 kj.2| ^ (1 : ℝ) ≤
        ∑' kj : ℕ × ℕ,
          barNat (kj.1 * kj.2) ^ (1 * μ) * |fourierLegendreCoeff f kj.1 kj.2| ^ (1 : ℝ) :=
      hf.1.sum_le_tsum S fun kj _ ↦
        mul_nonneg (Real.rpow_nonneg (barNat_pos _).le _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hnorm := hf.2
    rw [smoothnessNorm_def, div_one, Real.rpow_one] at hnorm
    exact hle.trans hnorm
  exact h1.trans ((mul_le_mul_of_nonneg_right hball hM).trans_eq (one_mul M))

end Papers.arxiv_2407_03327
