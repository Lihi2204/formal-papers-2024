module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Diamantidis, Takis
   Konstantopoulos, Linglong Yuan, "A combinatorial approach to phase transitions in random
   graph isomorphism problems", arXiv:2410.00214, https://arxiv.org/abs/2410.00214. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00214.CommonSubgraphCorr
public import Papers.arxiv_2410_00214.PhaseII

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Common-Subgraph Threshold Sequences and Five-Region Second-Moment Asymptotics

Threshold sequences `commonLowerSeq` and `commonUpperSeq`, parameter swap symmetries `(p, q) ↔
(q, p)`, elementary combinatorial and convex-quadratic estimates, and the five-region asymptotic
bounds for the normalized second-moment summands `\mathsf{T}_{d,r}` in Section 4 of
Diamantidis–Konstantopoulos–Yuan (`arXiv:2410.00214v2`), proved under standard Lean axioms:

1. Lower and upper common-subgraph threshold sequences `commonLowerSeq` and `commonUpperSeq`,
   their divergence and logarithmic-growth properties, and swap symmetries `lamW_symm`,
   `lamR_symm`, `mStarReal_symm`, `mStar_symm`, `commonLowerSeq_symm`, and
   `commonUpperSeq_symm`.
2. Elementary binomial, falling-factorial, and logarithmic-factorial (`log_factorial_le`) upper
   bounds.
3. Auxiliary convex quadratics `polyP` and `polyQ` and the five asymptotic region bounds:
   `eventually_termT_zero_zero_le_chiUpper`, `limsup_termT_zero_zero_le_one`,
   `tendsto_termT_diag_m_zero`, `tendsto_sum_termT_small_r_zero`,
   `tendsto_sum_termT_large_r_zero`, `tendsto_sum_termT_strict_large_r_zero`,
   `tendsto_sum_termT_r_le_d_zero`, `tendsto_sum_termT_d_le_r_zero`, and
   `tendsto_sum_termT_d_lt_r_zero`, bundled in `prop_allterms`.
4. Combined second-moment ratio convergence `tendsto_second_moment_ratio_partialIsoCount_one`
   and `limsup_second_moment_ratio_partialIsoCount_le_one`.

## Main declarations

- `commonLowerSeq`, `commonLowerSeq_def`, `commonUpperSeq`, `commonUpperSeq_def`,
  `lamW_symm`, `lamR_symm`, `mStarReal_symm`, `mStar_symm`,
  `commonLowerSeq_symm`, `commonUpperSeq_symm`.
- `descFactorial_le_pow`, `choose_le_pow`, `choose_le_pow_sub`, `log_factorial_le`.
- `polyP`, `polyP_def`, `polyQ`, `polyQ_def`.
- `eventually_termT_zero_zero_le_chiUpper`, `limsup_termT_zero_zero_le_one`,
  `tendsto_termT_diag_m_zero`, `tendsto_sum_termT_small_r_zero`,
  `tendsto_sum_termT_large_r_zero`, `tendsto_sum_termT_strict_large_r_zero`,
  `tendsto_sum_termT_r_le_d_zero`, `tendsto_sum_termT_d_le_r_zero`,
  `tendsto_sum_termT_d_lt_r_zero`, `prop_allterms`.
- `tendsto_second_moment_ratio_partialIsoCount_one`,
  `limsup_second_moment_ratio_partialIsoCount_le_one`.

## Source correspondence

- `isomphasetr_arxivV2.tex` `\label{thm2}` threshold sequences: `commonLowerSeq`,
  `commonUpperSeq`.
- `isomphasetr_arxivV2.tex` `\label{allterms}` (i)–(v),
  `\label{logT}` (L2635–2905): `polyP`, `polyQ`, `limsup_termT_zero_zero_le_one`,
  `tendsto_termT_diag_m_zero`, `tendsto_sum_termT_small_r_zero`,
  `tendsto_sum_termT_large_r_zero`, `tendsto_sum_termT_strict_large_r_zero`,
  `tendsto_sum_termT_d_le_r_zero`, `prop_allterms`.
- `isomphasetr_arxivV2.tex` Concluding proof of `\label{thm2}` (L2907–2912):
  `limsup_second_moment_ratio_partialIsoCount_le_one`,
  `tendsto_second_moment_ratio_partialIsoCount_one`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_00214

open Filter Asymptotics MeasureTheory
open scoped Finset Nat Topology

/-! ### 1. Threshold sequences and `(p, q) ↔ (q, p)` swap symmetries -/

section ThresholdsAndSymmetry

/-- Lower common-subgraph threshold sequence
`m_-(n) = \lfloor m_*(n) - C_n / \log n \rfloor`. -/
@[expose] noncomputable def commonLowerSeq (p q : ℝ) (C : ℕ → ℝ) (n : ℕ) : ℕ :=
  Nat.floor (mStar p q n - C n / Real.log n)

/-- Unfolding identity for `commonLowerSeq`. -/
theorem commonLowerSeq_def (p q : ℝ) (C : ℕ → ℝ) (n : ℕ) :
    commonLowerSeq p q C n = Nat.floor (mStar p q n - C n / Real.log n) := rfl

/-- Upper common-subgraph threshold sequence
`m_+(n) = \lceil m_*(n) + C_n / \log n \rceil`. -/
@[expose] noncomputable def commonUpperSeq (p q : ℝ) (C : ℕ → ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (mStar p q n + C n / Real.log n)

/-- Unfolding identity for `commonUpperSeq`. -/
theorem commonUpperSeq_def (p q : ℝ) (C : ℕ → ℝ) (n : ℕ) :
    commonUpperSeq p q C n = Nat.ceil (mStar p q n + C n / Real.log n) := rfl

/-- Swap symmetry `lamW p q x = lamW q p x`. -/
theorem lamW_symm (p q x : ℝ) : lamW p q x = lamW q p x := by
  rw [lamW_def, lamW_def, lam_symm p q]

/-- Swap symmetry `lamR p q x = lamR q p x`. -/
theorem lamR_symm (p q x : ℝ) : lamR p q x = lamR q p x := by
  rw [lamR_def, lamR_def, lam_symm p q]

/-- Swap symmetry `mStarReal p q x = mStarReal q p x` for `0 < \lambda(p, q)` and `1 \le x`. -/
theorem mStarReal_symm {p q x : ℝ} (hlam : 0 < lam p q) (hx : 1 ≤ x) :
    mStarReal p q x = mStarReal q p x := by
  have hlam' : 0 < lam q p := lam_symm p q ▸ hlam
  have hy : 0 < mStarReal q p x := lt_of_lt_of_le zero_lt_one (mStarReal_ge_one q p x)
  rw [mStarReal_eq_iff hlam hx hy, lamW_symm p q, mStarReal_eq hlam' hx, lamR_symm q p]

/-- Swap symmetry `mStar p q n = mStar q p n` for `0 < \lambda(p, q)` and `1 \le n`. -/
theorem mStar_symm {p q : ℝ} (hlam : 0 < lam p q) {n : ℕ} (hn : 1 ≤ n) :
    mStar p q n = mStar q p n :=
  mStarReal_symm hlam (by exact_mod_cast hn)

/-- Swap symmetry `commonLowerSeq p q C n = commonLowerSeq q p C n` for `(p, q) ∈ \mathbb{Y}` and
`1 \le n`. -/
theorem commonLowerSeq_symm {p q : ℝ} (hpq : (p, q) ∈ admissibleRegion) (C : ℕ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    commonLowerSeq p q C n = commonLowerSeq q p C n := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  rw [commonLowerSeq_def, commonLowerSeq_def, mStar_symm (lam_pos hp hq) hn]

/-- Swap symmetry `commonUpperSeq p q C n = commonUpperSeq q p C n` for `(p, q) ∈ \mathbb{Y}` and
`1 \le n`. -/
theorem commonUpperSeq_symm {p q : ℝ} (hpq : (p, q) ∈ admissibleRegion) (C : ℕ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    commonUpperSeq p q C n = commonUpperSeq q p C n := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  rw [commonUpperSeq_def, commonUpperSeq_def, mStar_symm (lam_pos hp hq) hn]

/-- Divergence `commonLowerSeq p q C n \to \infty` when `0 < \lambda(p, q)` and
`C_n / \log n \to 0`. -/
theorem tendsto_commonLowerSeq_atTop {p q : ℝ} (hlam : 0 < lam p q) {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto (commonLowerSeq p q C) atTop atTop :=
  tendsto_floor_mStar_atTop hlam hC_div

/-- Divergence `commonUpperSeq p q C n \to \infty` when `0 < \lambda(p, q)` and
`C_n / \log n \to 0`. -/
theorem tendsto_commonUpperSeq_atTop {p q : ℝ} (hlam : 0 < lam p q) {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto (commonUpperSeq p q C) atTop atTop :=
  tendsto_ceil_mStar_atTop hlam hC_div

/-- Logarithmic growth `commonLowerSeq p q C n = O(\log n)` when `0 < \lambda(p, q)` and
`C_n / \log n \to 0`. -/
theorem isBigO_commonLowerSeq_log {p q : ℝ} (hlam : 0 < lam p q) {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    (fun n : ℕ ↦ (commonLowerSeq p q C n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log n) :=
  isBigO_floor_mStar_log hlam hC_div

/-- Logarithmic growth `commonUpperSeq p q C n = O(\log n)` when `0 < \lambda(p, q)` and
`C_n / \log n \to 0`. -/
theorem isBigO_commonUpperSeq_log {p q : ℝ} (hlam : 0 < lam p q) {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    (fun n : ℕ ↦ (commonUpperSeq p q C n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log n) :=
  isBigO_ceil_mStar_log hlam hC_div

private lemma eventually_one_le_commonLowerSeq {p q : ℝ} (hlam : 0 < lam p q) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ commonLowerSeq p q C n :=
  (lamW_mStar_sub_floor_bounds hlam hC_top hC_div).mono fun _ h ↦ h.1

private lemma eventually_log_gt_linear_add_commonLowerSeq {p q : ℝ} (hlam : 0 < lam p q)
    {C : ℕ → ℝ} (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      (commonLowerSeq p q C n : ℝ) / (4 * lam p q) +
        (1 / 2) * Real.log (commonLowerSeq p q C n) - 1 / 2 - 1 / (4 * lam p q) <
        Real.log n :=
  eventually_log_gt_linear_add hlam hC_top hC_div

end ThresholdsAndSymmetry

/-! ### 2. Elementary combinatorial, factorial, and convex-quadratic upper bounds -/

section ElementaryBounds

/-- Falling-factorial upper bound `(m)_d \le m^d`. -/
theorem descFactorial_le_pow (m d : ℕ) : m.descFactorial d ≤ m ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le m d) ih

/-- Binomial-coefficient upper bound `\binom{m}{d} \le m^d`. -/
theorem choose_le_pow (m d : ℕ) : m.choose d ≤ m ^ d := by
  calc
    m.choose d ≤ d ! * m.choose d := Nat.le_mul_of_pos_left _ (Nat.factorial_pos d)
    _ = m.descFactorial d := (Nat.descFactorial_eq_factorial_mul_choose m d).symm
    _ ≤ m ^ d := descFactorial_le_pow m d

/-- Complementary binomial-coefficient upper bound `\binom{m}{d} \le m^{m - d}` for `d \le m`. -/
theorem choose_le_pow_sub {m d : ℕ} (hd : d ≤ m) : m.choose d ≤ m ^ (m - d) := by
  rw [← Nat.choose_symm hd]
  exact choose_le_pow m (m - d)

private lemma descFactorial_le_factorial (m d : ℕ) : m.descFactorial d ≤ m ! := by
  by_cases hd : d ≤ m
  · calc
      m.descFactorial d = d ! * m.choose d := Nat.descFactorial_eq_factorial_mul_choose m d
      _ ≤ d ! * m.choose d * (m - d)! := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
      _ = m.choose d * d ! * (m - d)! := by ring
      _ = m ! := Nat.choose_mul_factorial_mul_factorial hd
  · rw [Nat.descFactorial_of_lt (not_le.mp hd)]
    exact Nat.zero_le _

/-- Elementary upper bound `\log(m!) \le m \log m - m + \log m + 1` for `m \ge 1`. -/
theorem log_factorial_le (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m ! : ℝ) ≤ (m : ℝ) * Real.log m - (m : ℝ) + Real.log m + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => simp
  | succ k ih =>
    have ihk := ih (by omega : 1 ≤ k + 1)
    set x : ℝ := ((k + 1 : ℕ) : ℝ)
    have hx : 0 < x := by positivity
    have hx1 : 0 < x + 1 := by linarith
    have hfact_pos : (0 : ℝ) < ((k + 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hcast : ((k + 1 + 1 : ℕ) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
    have hstep_log : Real.log (((k + 1 + 1)! : ℕ) : ℝ) =
        Real.log (x + 1) + Real.log ((k + 1)! : ℝ) := by
      rw [Nat.factorial_succ (k + 1), Nat.cast_mul, hcast, Real.log_mul hx1.ne' hfact_pos.ne']
    have hlog_div : (x + 1) * (Real.log x - Real.log (x + 1)) ≤ -1 := by
      have hle := Real.log_le_sub_one_of_pos (div_pos hx hx1)
      rw [Real.log_div hx.ne' hx1.ne'] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hx1.le
      have hrhs : (x + 1) * (x / (x + 1) - 1) = -1 := by field_simp [hx1.ne']; ring
      linarith
    rw [hstep_log, hcast]
    nlinarith

private lemma convex_quad_le_max {a : ℝ} (ha : 0 ≤ a) (b c₀ : ℝ) {u x v : ℝ}
    (hux : u ≤ x) (hxv : x ≤ v) :
    a * x ^ 2 + b * x + c₀ ≤ max (a * u ^ 2 + b * u + c₀) (a * v ^ 2 + b * v + c₀) := by
  rcases le_total (a * (x + u) + b) 0 with hneg | hpos
  · have h1 : (x - u) * (a * (x + u) + b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
    exact le_trans (by nlinarith) (le_max_left _ _)
  · have h1 : 0 ≤ a * (v + x) + b := by nlinarith
    have h2 : 0 ≤ (v - x) * (a * (v + x) + b) := mul_nonneg (by linarith) h1
    exact le_trans (by nlinarith) (le_max_right _ _)

private lemma convex_binom_quad_le_max {a : ℝ} (ha : 0 ≤ a) (b c₀ : ℝ) {u x v : ℝ}
    (hux : u ≤ x) (hxv : x ≤ v) :
    a * (x * (x - 1) / 2) + b * x + c₀ ≤
      max (a * (u * (u - 1) / 2) + b * u + c₀) (a * (v * (v - 1) / 2) + b * v + c₀) := by
  have h := convex_quad_le_max (a := a / 2) (by positivity) (b - a / 2) c₀ hux hxv
  convert h using 1
  · ring
  · congr 1 <;> ring

end ElementaryBounds

/-! ### 3. Auxiliary convex quadratics and five-region asymptotic estimates -/

section FiveRegionBounds

/-- Separable convex quadratic polynomial
`P(x, y) = (x + y)(2 \log m - \log n) + \frac{1 - \gamma}{\lambda} \frac{x(x-1)}{2} +
\frac{\gamma}{\lambda} \frac{y(y-1)}{2}` governing the small-`r` regime. -/
@[expose] noncomputable def polyP (p q : ℝ) (n m : ℕ) (x y : ℝ) : ℝ :=
  (x + y) * (2 * Real.log m - Real.log n) +
    ((1 - gammaParam p q) / lam p q) * (x * (x - 1) / 2) +
    (gammaParam p q / lam p q) * (y * (y - 1) / 2)

/-- Unfolding identity for `polyP`. -/
theorem polyP_def (p q : ℝ) (n m : ℕ) (x y : ℝ) :
    polyP p q n m x y =
      (x + y) * (2 * Real.log m - Real.log n) +
        ((1 - gammaParam p q) / lam p q) * (x * (x - 1) / 2) +
        (gammaParam p q / lam p q) * (y * (y - 1) / 2) := rfl

/-- Separable convex quadratic polynomial
`Q(x, y) = (3m - x - y) \log m - m - (x + y) \log n + \frac{1 - \gamma}{\lambda} \frac{x(x-1)}{2}
+ \frac{\gamma}{\lambda} \frac{y(y-1)}{2}` governing the large-`r` regime. -/
@[expose] noncomputable def polyQ (p q : ℝ) (n m : ℕ) (x y : ℝ) : ℝ :=
  (3 * (m : ℝ) - x - y) * Real.log m - (m : ℝ) - (x + y) * Real.log n +
    ((1 - gammaParam p q) / lam p q) * (x * (x - 1) / 2) +
    (gammaParam p q / lam p q) * (y * (y - 1) / 2)

/-- Unfolding identity for `polyQ`. -/
theorem polyQ_def (p q : ℝ) (n m : ℕ) (x y : ℝ) :
    polyQ p q n m x y =
      (3 * (m : ℝ) - x - y) * Real.log m - (m : ℝ) - (x + y) * Real.log n +
        ((1 - gammaParam p q) / lam p q) * (x * (x - 1) / 2) +
        (gammaParam p q / lam p q) * (y * (y - 1) / 2) := rfl

private lemma cast_choose_two_terms (k : ℕ) :
    (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  rcases k with _ | m
  · simp
  · have hdesc := Nat.descFactorial_eq_factorial_mul_choose (m + 1) 2
    have htwo : (m + 1).descFactorial 2 = (m + 1) * m := by
      simp [Nat.descFactorial_succ, mul_comm]
    have hnat : 2 * (m + 1).choose 2 = (m + 1) * m := by
      simpa [Nat.factorial] using hdesc.symm.trans htwo
    have hreal : (2 : ℝ) * ((m + 1).choose 2 : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
      exact_mod_cast hnat
    have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
    rw [hsub]; linarith

private lemma card_filter_Icc_prod_le {m : ℕ} (hm1 : 1 ≤ m) (P : ℕ × ℕ → Prop)
    [DecidablePred P] :
    (((Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter P).card : ℝ) ≤ 4 * (m : ℝ) ^ 2 := by
  have hsub : ((Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter P).card ≤
      (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).card := Finset.card_filter_le _ _
  rw [Finset.card_product, Nat.card_Icc, Nat.sub_zero] at hsub
  have hle_nat : ((Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter P).card ≤ 4 * m ^ 2 :=
    hsub.trans (by nlinarith)
  exact_mod_cast hle_nat

private lemma eventually_two_mul_lt_of_isBigO_log {m : ℕ → ℕ}
    (hm_log : (fun n : ℕ ↦ (m n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log n)) :
    ∀ᶠ n : ℕ in atTop, 2 * m n < n := by
  have hlog_id : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    (hm_log.trans_isLittleO hlog_id).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop 1,
    hdiv.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn1 hlt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [div_lt_iff₀ hn_pos] at hlt
  have h2 : ((2 * m n : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
  exact Nat.cast_lt.mp h2

private lemma tendsto_pow_four_div_natCast_of_isBigO_log {m : ℕ → ℕ}
    (hm_log : (fun n : ℕ ↦ (m n : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log n)) :
    Tendsto (fun n : ℕ ↦ (m n : ℝ) ^ 4 / (n : ℝ)) atTop (𝓝 0) := by
  have hlog : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ)) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) atTop (𝓝 0) :=
    (hm_log.trans_isLittleO hlog).tendsto_div_nhds_zero
  have hp4 : Tendsto (fun n : ℕ ↦ ((m n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) ^ 4) atTop (𝓝 0) := by
    simpa using ht.pow 4
  refine hp4.congr' (Eventually.of_forall fun n ↦ ?_)
  rw [div_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num

private lemma chiUpper_pos_of_two_mul_lt {n m : ℕ} (h2m : 2 * m < n) :
    0 < chiUpper n m := by
  rw [chiUpper_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub_pos : 0 < (n : ℝ) - 2 * (m : ℝ) := by
    have hlt : ((2 * m : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr h2m
    push_cast at hlt; linarith
  positivity

private lemma inv_tau_rpow_eq_exp {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (d r : ℕ) :
    (1 / tau p q) ^
        ((1 - gammaParam p q) * (d.choose 2 : ℝ) + gammaParam p q * (r.choose 2 : ℝ)) =
      Real.exp
        (((1 - gammaParam p q) / lam p q) * ((d : ℝ) * ((d : ℝ) - 1) / 2) +
          (gammaParam p q / lam p q) * ((r : ℝ) * ((r : ℝ) - 1) / 2)) := by
  have htau_pos : 0 < tau p q := tau_pos hp hq
  have hinv_pos : 0 < 1 / tau p q := one_div_pos.mpr htau_pos
  have hlam_pos : 0 < lam p q := lam_pos hp hq
  have hlog_eq : Real.log (1 / tau p q) = 1 / lam p q := by rw [lam_def, one_div_one_div]
  rw [Real.rpow_def_of_pos hinv_pos, hlog_eq, cast_choose_two_terms d, cast_choose_two_terms r]
  congr 1; field_simp [hlam_pos.ne']

/-- Eventual upper bound `termT (Fin n) (Fin n) p q (m n) 0 0 \le chiUpper n (m n)` along
`m = commonLowerSeq p q C`. -/
theorem eventually_termT_zero_zero_le_chiUpper {p q : unitInterval}
    (hpq : ((p : ℝ), (q : ℝ)) ∈ admissibleRegion) {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      termT (Fin n) (Fin n) p q (commonLowerSeq (p : ℝ) (q : ℝ) C n) 0 0 ≤
        chiUpper n (commonLowerSeq (p : ℝ) (q : ℝ) C n) := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  have hm_log := isBigO_commonLowerSeq_log (lam_pos hp hq) hC_div
  filter_upwards [eventually_two_mul_lt_of_isBigO_log hm_log] with n h2m
  exact (termT_le_termupeq1 (U := Fin n) (V := Fin n) (Fintype.card_fin n)
    (Fintype.card_fin n) h2m hpq (le_rfl : 0 ≤ 0)
    (Nat.zero_le (commonLowerSeq (p : ℝ) (q : ℝ) C n))).trans_eq (by simp)

/-- Asymptotic upper bound `\limsup_{n \to \infty} \mathsf{T}_{0,0} \le 1` along
`commonLowerSeq`. -/
theorem limsup_termT_zero_zero_le_one {p q : unitInterval}
    (hpq : ((p : ℝ), (q : ℝ)) ∈ admissibleRegion) {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Filter.limsup
      (fun n : ℕ ↦
        termT (Fin n) (Fin n) p q (commonLowerSeq (p : ℝ) (q : ℝ) C n) 0 0)
      atTop ≤ 1 := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  have hchi := tendsto_chiUpper_one (isBigO_commonLowerSeq_log (lam_pos hp hq) hC_div)
  let f : ℕ → ℝ := fun n ↦ termT (Fin n) (Fin n) p q (commonLowerSeq (p : ℝ) (q : ℝ) C n) 0 0
  have hbdd : atTop.IsBoundedUnder (· ≥ ·) f :=
    ⟨0, Filter.eventually_map.mpr
      (Eventually.of_forall fun n ↦ termT_nonneg (Fin n) (Fin n) p q _ 0 0)⟩
  exact (Filter.limsup_le_limsup (eventually_termT_zero_zero_le_chiUpper hpq hC_div)
    hbdd.isCobounded_le hchi.isBoundedUnder_le).trans_eq hchi.limsup_eq

/-- Diagonal vanishing limit `\lim_{n \to \infty} \mathsf{T}_{m(n), m(n)} = 0` along
`commonLowerSeq`. -/
theorem tendsto_termT_diag_m_zero {p q : unitInterval}
    (hpq : ((p : ℝ), (q : ℝ)) ∈ admissibleRegion) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
        termT (Fin n) (Fin n) p q m m m)
      atTop (𝓝 0) := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  have hlam : 0 < lam (p : ℝ) (q : ℝ) := lam_pos hp hq
  have hm_top := tendsto_commonLowerSeq_atTop hlam hC_div
  have hm_log := isBigO_commonLowerSeq_log hlam hC_div
  have hchi := tendsto_chiUpper_one hm_log
  have hpsi :
      Tendsto (fun n : ℕ ↦ psiParam (p : ℝ) (q : ℝ) (1 / 2) (commonLowerSeq (p : ℝ) (q : ℝ) C n))
        atTop (𝓝 1) :=
    (tendsto_psiParam_one hpq (by norm_num : (0 : ℝ) < 1 / 2)).comp hm_top
  have hdesc_sq :
      Tendsto (fun n : ℕ ↦ ((n.descFactorial (commonLowerSeq (p : ℝ) (q : ℝ) C n) : ℝ) /
        (n : ℝ) ^ (commonLowerSeq (p : ℝ) (q : ℝ) C n)) ^ 2) atTop (𝓝 1) := by
    simpa using (tendsto_descFactorial_div_pow hm_log).pow 2
  have hEN_inv :
      Tendsto (fun n : ℕ ↦
        let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
        ((n.choose m : ℝ) * (n.descFactorial m : ℝ) * tau (p : ℝ) (q : ℝ) ^ m.choose 2)⁻¹)
        atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_partialIsoExpect_floor_atTop hp hq hC_top hC_div)
  have hupp_lim :
      Tendsto (fun n : ℕ ↦
        let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
        chiUpper n m * psiParam (p : ℝ) (q : ℝ) (1 / 2) m *
          (((n.descFactorial m : ℝ) / (n : ℝ) ^ m) ^ 2) *
          ((n.choose m : ℝ) * (n.descFactorial m : ℝ) * tau (p : ℝ) (q : ℝ) ^ m.choose 2)⁻¹)
        atTop (𝓝 0) := by
    simpa using ((hchi.mul hpsi).mul hdesc_sq).mul hEN_inv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp_lim
    (Eventually.of_forall fun n ↦ termT_nonneg (Fin n) (Fin n) p q _ _ _) ?_
  filter_upwards [eventually_two_mul_lt_of_isBigO_log hm_log] with n h2m
  set m := commonLowerSeq (p : ℝ) (q : ℝ) C n
  dsimp only
  have hmn : m ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have htau_pos : 0 < tau (p : ℝ) (q : ℝ) := tau_pos hp hq
  have hcm : (1 / 2 : ℝ) * (m : ℝ) ≤ (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  refine (termT_le_termupeq2 (Fintype.card_fin n) (Fintype.card_fin n) h2m hpq
    le_rfl le_rfl hcm).trans_eq ?_
  have hexp :
      (1 - gammaParam (p : ℝ) (q : ℝ)) * (m.choose 2 : ℝ) +
        gammaParam (p : ℝ) (q : ℝ) * (m.choose 2 : ℝ) = (m.choose 2 : ℝ) := by ring
  rw [Nat.choose_self, Nat.cast_one, mul_one, mul_one, Nat.descFactorial_self, hexp,
    Real.rpow_natCast, div_pow, one_pow, pow_add]
  have hdesc_eq : (n.descFactorial m : ℝ) = (m ! : ℝ) * (n.choose m : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n m
  have hchoose_pos : (0 : ℝ) < (n.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmn)
  have hfact_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow_ne : (n : ℝ) ^ m ≠ 0 := pow_ne_zero _ hn_pos.ne'
  have htau_ne : tau (p : ℝ) (q : ℝ) ^ m.choose 2 ≠ 0 := pow_ne_zero _ htau_pos.ne'
  rw [hdesc_eq]; field_simp [hchoose_pos.ne', hfact_ne, hpow_ne, htau_ne]

private lemma termT_le_chiUpper_mul_exp_polyP {p q : unitInterval}
    (hpq : ((p : ℝ), (q : ℝ)) ∈ admissibleRegion) {n m d r : ℕ}
    (hm1 : 1 ≤ m) (h2m : 2 * m < n) (hrd : r ≤ d) (hdm : d ≤ m) :
    termT (Fin n) (Fin n) p q m d r ≤
      chiUpper n m * Real.exp (polyP (p : ℝ) (q : ℝ) n m d r) := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  set P : ℝ := (p : ℝ)
  set Q : ℝ := (q : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchi_pos : 0 < chiUpper n m := chiUpper_pos_of_two_mul_lt h2m
  have htau_pos : 0 < tau P Q := tau_pos hp hq
  set E : ℝ :=
    (1 / tau P Q) ^
      ((1 - gammaParam P Q) * (d.choose 2 : ℝ) + gammaParam P Q * (r.choose 2 : ℝ))
  have hE_nn : 0 ≤ E := Real.rpow_nonneg (one_div_nonneg.mpr htau_pos.le) _
  have hc_d : (m.choose d : ℝ) ≤ (m : ℝ) ^ d := by exact_mod_cast choose_le_pow m d
  have hc_r : (m.choose r : ℝ) ≤ (m : ℝ) ^ r := by exact_mod_cast choose_le_pow m r
  have hd_d : (m.descFactorial d : ℝ) ≤ (m : ℝ) ^ d := by
    exact_mod_cast descFactorial_le_pow m d
  have hd_r : (m.descFactorial r : ℝ) ≤ (m : ℝ) ^ r := by
    exact_mod_cast descFactorial_le_pow m r
  have hcomb :
      (m.choose d : ℝ) * (m.choose r : ℝ) *
          ((m.descFactorial d : ℝ) * (m.descFactorial r : ℝ) / (n : ℝ) ^ (d + r)) ≤
        (m : ℝ) ^ (2 * (d + r)) / (n : ℝ) ^ (d + r) := by
    calc
      (m.choose d : ℝ) * (m.choose r : ℝ) *
          ((m.descFactorial d : ℝ) * (m.descFactorial r : ℝ) / (n : ℝ) ^ (d + r))
        ≤ (m : ℝ) ^ d * (m : ℝ) ^ r *
            ((m : ℝ) ^ d * (m : ℝ) ^ r / (n : ℝ) ^ (d + r)) := by gcongr
      _ = (m : ℝ) ^ (2 * (d + r)) / (n : ℝ) ^ (d + r) := by
          rw [show 2 * (d + r) = d + r + d + r by omega, pow_add, pow_add, pow_add]; ring
  have hpow_exp :
      (m : ℝ) ^ (2 * (d + r)) / (n : ℝ) ^ (d + r) =
        Real.exp (((d : ℝ) + (r : ℝ)) * (2 * Real.log m - Real.log n)) := by
    have hm_pow : (m : ℝ) ^ (2 * (d + r)) =
        Real.exp (((2 * (d + r) : ℕ) : ℝ) * Real.log m) := by
      conv_lhs => rw [← Real.exp_log hm_pos, ← Real.exp_nat_mul]
    have hn_pow : (n : ℝ) ^ (d + r) = Real.exp (((d + r : ℕ) : ℝ) * Real.log n) := by
      conv_lhs => rw [← Real.exp_log hn_pos, ← Real.exp_nat_mul]
    rw [hm_pow, hn_pow, ← Real.exp_sub]; congr 1; push_cast; ring
  calc
    termT (Fin n) (Fin n) p q m d r
      ≤ chiUpper n m *
          ((m.choose d : ℝ) * (m.choose r : ℝ) *
            ((m.descFactorial d : ℝ) * (m.descFactorial r : ℝ) / (n : ℝ) ^ (d + r))) * E := by
        refine (termT_le_termupeq1 (Fintype.card_fin n) (Fintype.card_fin n)
          h2m hpq hrd hdm).trans_eq ?_
        ring
    _ ≤ chiUpper n m * ((m : ℝ) ^ (2 * (d + r)) / (n : ℝ) ^ (d + r)) * E := by gcongr
    _ = chiUpper n m * Real.exp (polyP P Q n m d r) := by
        rw [hpow_exp, show E = _ from inv_tau_rpow_eq_exp hp hq d r, mul_assoc, ← Real.exp_add,
          polyP_def]
        congr 2; ring

private lemma polyP_le_five_vertices {p q c : ℝ} (hpq : (p, q) ∈ admissibleRegion)
    {n m : ℕ} {x y : ℝ} (hx1 : 1 ≤ x) (hxm : x ≤ (m : ℝ)) (hy0 : 0 ≤ y)
    (hyx : y ≤ x) (hycm : y ≤ c * (m : ℝ)) :
    polyP p q n m x y ≤
      max (polyP p q n m 1 0)
        (max (polyP p q n m 1 1)
          (max (polyP p q n m m 0)
            (max (polyP p q n m (c * m) (c * m)) (polyP p q n m m (c * m))))) := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  have hgam := half_lt_gammaParam_le_one hpq
  have hlam : 0 < lam p q := lam_pos hp hq
  have ha₁ : 0 ≤ (1 - gammaParam p q) / lam p q :=
    div_nonneg (sub_nonneg.mpr hgam.2) hlam.le
  have ha₂ : 0 ≤ gammaParam p q / lam p q := div_nonneg (by linarith [hgam.1]) hlam.le
  have ha_diag : 0 ≤ 1 / lam p q := one_div_nonneg.mpr hlam.le
  set L : ℝ := 2 * Real.log m - Real.log n
  have hx0_bound : polyP p q n m x 0 ≤ max (polyP p q n m 1 0) (polyP p q n m m 0) := by
    have h := convex_binom_quad_le_max ha₁ L 0 hx1 hxm
    convert h using 1
    · rw [polyP_def]; ring
    · congr 1 <;> { rw [polyP_def]; ring }
  rcases le_total x (c * (m : ℝ)) with hx_le | hx_ge
  · have hy_step : polyP p q n m x y ≤ max (polyP p q n m x 0) (polyP p q n m x x) := by
      have h := convex_binom_quad_le_max ha₂ L
        (((1 - gammaParam p q) / lam p q) * (x * (x - 1) / 2) + L * x) hy0 hyx
      convert h using 1
      · rw [polyP_def]; ring
      · congr 1 <;> { rw [polyP_def]; ring }
    have hxx_bound : polyP p q n m x x ≤
        max (polyP p q n m 1 1) (polyP p q n m (c * m) (c * m)) := by
      have h := convex_binom_quad_le_max ha_diag (2 * L) 0 hx1 hx_le
      convert h using 1
      · rw [polyP_def]; field_simp [hlam.ne']; ring
      · congr 1 <;> { rw [polyP_def]; field_simp [hlam.ne']; ring }
    refine hy_step.trans (max_le ?_ ?_)
    · exact hx0_bound.trans (max_le (le_max_left _ _)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    · exact hxx_bound.trans (max_le
        (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
  · have hy_step :
        polyP p q n m x y ≤ max (polyP p q n m x 0) (polyP p q n m x (c * m)) := by
      have h := convex_binom_quad_le_max ha₂ L
        (((1 - gammaParam p q) / lam p q) * (x * (x - 1) / 2) + L * x) hy0 hycm
      convert h using 1
      · rw [polyP_def]; ring
      · congr 1 <;> { rw [polyP_def]; ring }
    have hxcm_bound : polyP p q n m x (c * m) ≤
        max (polyP p q n m (c * m) (c * m)) (polyP p q n m m (c * m)) := by
      have h := convex_binom_quad_le_max ha₁ L
        ((gammaParam p q / lam p q) * ((c * m) * ((c * m) - 1) / 2) + L * (c * m)) hx_ge hxm
      convert h using 1
      · rw [polyP_def]; ring
      · congr 1 <;> { rw [polyP_def]; ring }
    refine hy_step.trans (max_le ?_ ?_)
    · exact hx0_bound.trans (max_le (le_max_left _ _)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    · exact hxcm_bound.trans
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

private lemma tendsto_log_div_commonLowerSeq {p q : ℝ} (hlam : 0 < lam p q) {C : ℕ → ℝ}
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Real.log n / (commonLowerSeq p q C n : ℝ))
        atTop (𝓝 (1 / (4 * lam p q))) ∧
      Tendsto (fun n : ℕ ↦ Real.log (commonLowerSeq p q C n) / (commonLowerSeq p q C n : ℝ))
        atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ 1 / (commonLowerSeq p q C n : ℝ)) atTop (𝓝 0) := by
  have hm_coe_top : Tendsto (fun n : ℕ ↦ (commonLowerSeq p q C n : ℝ)) atTop atTop :=
    tendsto_floor_mStar_coe_atTop hlam hC_div
  have h1 : Tendsto (fun n : ℕ ↦ Real.log n / (commonLowerSeq p q C n : ℝ))
      atTop (𝓝 (1 / (4 * lam p q))) := by
    have hinv := (tendsto_floor_mStar_div_log hlam hC_div).inv₀ (by positivity)
    rw [← one_div] at hinv
    exact hinv.congr fun n ↦ inv_div _ _
  have h2 : Tendsto (fun n : ℕ ↦ Real.log (commonLowerSeq p q C n) / (commonLowerSeq p q C n : ℝ))
      atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hm_coe_top
  have h3 : Tendsto (fun n : ℕ ↦ 1 / (commonLowerSeq p q C n : ℝ)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp hm_coe_top).congr fun _ ↦ (one_div _).symm
  exact ⟨h1, h2, h3⟩

private lemma eventually_polyP_vertices_le_P10 {p q c : ℝ} (hpq : (p, q) ∈ admissibleRegion)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) {C : ℕ → ℝ} (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      let m := commonLowerSeq p q C n
      polyP p q n m 1 1 ≤ polyP p q n m 1 0 ∧
        polyP p q n m m 0 ≤ polyP p q n m 1 0 ∧
        polyP p q n m (c * m) (c * m) ≤ polyP p q n m 1 0 ∧
        polyP p q n m m (c * m) ≤ polyP p q n m 1 0 := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  have hlam : 0 < lam p q := lam_pos hp hq
  have hgam := half_lt_gammaParam_le_one hpq
  obtain ⟨hlogn_div, hlogm_div, hinv_m⟩ := tendsto_log_div_commonLowerSeq hlam hC_div
  have hL_div :
      Tendsto
        (fun n : ℕ ↦
          (2 * Real.log (commonLowerSeq p q C n) - Real.log n) /
            (commonLowerSeq p q C n : ℝ))
        atTop (𝓝 (-(1 / (4 * lam p q)))) := by
    simpa [sub_div, mul_div_assoc] using (hlogm_div.const_mul 2).sub hlogn_div
  have hv2 :
      Tendsto
        (fun n : ℕ ↦
          (2 * Real.log (commonLowerSeq p q C n) - Real.log n) /
              (commonLowerSeq p q C n : ℝ) +
            (1 - gammaParam p q) / (2 * lam p q))
        atTop (𝓝 ((1 - 2 * gammaParam p q) / (4 * lam p q))) := by
    convert hL_div.add (tendsto_const_nhds (x := (1 - gammaParam p q) / (2 * lam p q))) using 2
    field_simp [hlam.ne']; ring
  have hv2_neg : (1 - 2 * gammaParam p q) / (4 * lam p q) < 0 :=
    div_neg_of_neg_of_pos (by linarith [hgam.1]) (by positivity)
  have hv3 :
      Tendsto
        (fun n : ℕ ↦
          let m := commonLowerSeq p q C n
          2 * c * ((2 * Real.log m - Real.log n) / (m : ℝ)) +
            (1 / (2 * lam p q)) * c * (c - 1 / (m : ℝ)) -
            ((2 * Real.log m - Real.log n) / (m : ℝ)) * (1 / (m : ℝ)))
        atTop (𝓝 (-(c * (1 - c)) / (2 * lam p q))) := by
    have h := ((hL_div.const_mul (2 * c)).add
      (((tendsto_const_nhds (x := c)).sub hinv_m).const_mul ((1 / (2 * lam p q)) * c))).sub
      (hL_div.mul hinv_m)
    convert h using 2; field_simp [hlam.ne']; ring
  have hv3_neg : -(c * (1 - c)) / (2 * lam p q) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hc.1 (sub_pos.mpr hc.2))) (by positivity)
  have hv4 :
      Tendsto
        (fun n : ℕ ↦
          let m := commonLowerSeq p q C n
          (1 + c) * ((2 * Real.log m - Real.log n) / (m : ℝ)) +
            ((1 - gammaParam p q) / (2 * lam p q)) * (1 - 1 / (m : ℝ)) +
            (gammaParam p q / (2 * lam p q)) * c * (c - 1 / (m : ℝ)) -
            ((2 * Real.log m - Real.log n) / (m : ℝ)) * (1 / (m : ℝ)))
        atTop (𝓝 (-((1 - c) * (2 * gammaParam p q * (1 + c) - 1)) / (4 * lam p q))) := by
    have h := (((hL_div.const_mul (1 + c)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_m).const_mul
        ((1 - gammaParam p q) / (2 * lam p q)))).add
      (((tendsto_const_nhds (x := c)).sub hinv_m).const_mul
        ((gammaParam p q / (2 * lam p q)) * c))).sub
      (hL_div.mul hinv_m)
    convert h using 2; field_simp [hlam.ne']; ring
  have hv4_neg : -((1 - c) * (2 * gammaParam p q * (1 + c) - 1)) / (4 * lam p q) < 0 := by
    have h1c : 0 < 1 - c := sub_pos.mpr hc.2
    have h2g : 0 < 2 * gammaParam p q * (1 + c) - 1 := by nlinarith [hc.1, hgam.1]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos h1c h2g)) (by positivity)
  filter_upwards [eventually_one_le_commonLowerSeq hlam hC_top hC_div,
    hL_div.eventually (gt_mem_nhds (neg_neg_of_pos (by positivity))),
    hv2.eventually (gt_mem_nhds hv2_neg),
    hv3.eventually (gt_mem_nhds hv3_neg),
    hv4.eventually (gt_mem_nhds hv4_neg)]
    with n hm1 hL_lt0 hv2_lt0 hv3_lt0 hv4_lt0
  set m := commonLowerSeq p q C n
  dsimp only at hv3_lt0 hv4_lt0 ⊢
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
  have hP10_eq : polyP p q n m 1 0 = 2 * Real.log m - Real.log n := by rw [polyP_def]; ring
  have hL_neg : 2 * Real.log m - Real.log n < 0 :=
    (div_neg_iff.mp hL_lt0).resolve_left (fun h ↦ absurd h.2 (not_lt_of_gt hm_pos)) |>.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hP11 : polyP p q n m 1 1 = 2 * (2 * Real.log m - Real.log n) := by rw [polyP_def]; ring
    linarith [hP10_eq, hP11, hL_neg]
  · have hid :
        polyP p q n m m 0 - polyP p q n m 1 0 =
          ((m : ℝ) - 1) * (m : ℝ) *
            ((2 * Real.log m - Real.log n) / (m : ℝ) +
              (1 - gammaParam p q) / (2 * lam p q)) := by
      rw [polyP_def, polyP_def]; field_simp [hm_pos.ne', hlam.ne']; ring
    have hle := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sub_nonneg.mpr hm_ge1) hm_pos.le) hv2_lt0.le
    linarith [hid, hle]
  · have hid :
        polyP p q n m (c * m) (c * m) - polyP p q n m 1 0 =
          (m : ℝ) ^ 2 *
            (2 * c * ((2 * Real.log m - Real.log n) / (m : ℝ)) +
              (1 / (2 * lam p q)) * c * (c - 1 / (m : ℝ)) -
              ((2 * Real.log m - Real.log n) / (m : ℝ)) * (1 / (m : ℝ))) := by
      rw [polyP_def, polyP_def]; field_simp [hm_pos.ne', hlam.ne']; ring
    linarith [hid, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (m : ℝ)) hv3_lt0.le]
  · have hid :
        polyP p q n m m (c * m) - polyP p q n m 1 0 =
          (m : ℝ) ^ 2 *
            ((1 + c) * ((2 * Real.log m - Real.log n) / (m : ℝ)) +
              ((1 - gammaParam p q) / (2 * lam p q)) * (1 - 1 / (m : ℝ)) +
              (gammaParam p q / (2 * lam p q)) * c * (c - 1 / (m : ℝ)) -
              ((2 * Real.log m - Real.log n) / (m : ℝ)) * (1 / (m : ℝ))) := by
      rw [polyP_def, polyP_def]; field_simp [hm_pos.ne', hlam.ne']; ring
    linarith [hid, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (m : ℝ)) hv4_lt0.le]

/-- Small-`r` vanishing sum
`\lim_{n \to \infty} \sum_{r \le d,\, r \le c m,\, (d, r) \ne (0, 0)} \mathsf{T}_{d,r} = 0`
along `commonLowerSeq`. -/
theorem tendsto_sum_termT_small_r_zero {p q : unitInterval}
    (hpq : ((p : ℝ), (q : ℝ)) ∈ admissibleRegion) {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    {C : ℕ → ℝ} (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
        ∑ dr ∈ (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter
            (fun dr ↦ dr.2 ≤ dr.1 ∧ (dr.2 : ℝ) ≤ c * (m : ℝ) ∧ dr ≠ (0, 0)),
          termT (Fin n) (Fin n) p q m dr.1 dr.2)
      atTop (𝓝 0) := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  have hlam : 0 < lam (p : ℝ) (q : ℝ) := lam_pos hp hq
  have hm_log := isBigO_commonLowerSeq_log hlam hC_div
  have hupp_lim :
      Tendsto
        (fun n : ℕ ↦
          let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
          chiUpper n m * (4 * ((m : ℝ) ^ 4 / (n : ℝ))))
        atTop (𝓝 0) := by
    simpa using (tendsto_chiUpper_one hm_log).mul
      ((tendsto_pow_four_div_natCast_of_isBigO_log hm_log).const_mul 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp_lim
    (Eventually.of_forall fun n ↦
      Finset.sum_nonneg fun dr _ ↦ termT_nonneg (Fin n) (Fin n) p q _ dr.1 dr.2) ?_
  filter_upwards [eventually_one_le_commonLowerSeq hlam hC_top hC_div,
    eventually_two_mul_lt_of_isBigO_log hm_log,
    eventually_polyP_vertices_le_P10 hpq hc hC_top hC_div]
    with n hm1 h2m ⟨hP11_le, hPm0_le, hPcc_le, hPmc_le⟩
  set m := commonLowerSeq (p : ℝ) (q : ℝ) C n
  dsimp only
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchi_pos : 0 < chiUpper n m := chiUpper_pos_of_two_mul_lt h2m
  have hexp_P10 : Real.exp (polyP (p : ℝ) (q : ℝ) n m 1 0) = (m : ℝ) ^ 2 / (n : ℝ) := by
    have hP10_eq : polyP (p : ℝ) (q : ℝ) n m 1 0 = 2 * Real.log m - Real.log n := by
      rw [polyP_def]; ring
    rw [hP10_eq, Real.exp_sub, Real.exp_log hn_pos,
      show 2 * Real.log m = ((2 : ℕ) : ℝ) * Real.log m by norm_num,
      Real.exp_nat_mul, Real.exp_log hm_pos]
  let S := (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter
    (fun dr ↦ dr.2 ≤ dr.1 ∧ (dr.2 : ℝ) ≤ c * (m : ℝ) ∧ dr ≠ (0, 0))
  have hterm_le : ∀ dr ∈ S,
      termT (Fin n) (Fin n) p q m dr.1 dr.2 ≤ chiUpper n m * ((m : ℝ) ^ 2 / (n : ℝ)) := by
    intro dr hdr
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdr
    rcases hdr with ⟨⟨⟨_, hdm⟩, ⟨_, _⟩⟩, hrd, hrcm, hne⟩
    have hd1 : 1 ≤ dr.1 := by
      rcases eq_or_ne dr.1 0 with _ | _
      · exfalso; apply hne; ext <;> omega
      · omega
    have hpoly_le : polyP (p : ℝ) (q : ℝ) n m dr.1 dr.2 ≤ polyP (p : ℝ) (q : ℝ) n m 1 0 := by
      refine (polyP_le_five_vertices hpq (by exact_mod_cast hd1)
        (by exact_mod_cast hdm) (Nat.cast_nonneg _) (by exact_mod_cast hrd) hrcm).trans ?_
      exact max_le le_rfl (max_le hP11_le (max_le hPm0_le (max_le hPcc_le hPmc_le)))
    calc
      termT (Fin n) (Fin n) p q m dr.1 dr.2
        ≤ chiUpper n m * Real.exp (polyP (p : ℝ) (q : ℝ) n m dr.1 dr.2) :=
          termT_le_chiUpper_mul_exp_polyP hpq hm1 h2m hrd hdm
      _ ≤ chiUpper n m * Real.exp (polyP (p : ℝ) (q : ℝ) n m 1 0) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpoly_le) hchi_pos.le
      _ = chiUpper n m * ((m : ℝ) ^ 2 / (n : ℝ)) := by rw [hexp_P10]
  calc
    ∑ dr ∈ S, termT (Fin n) (Fin n) p q m dr.1 dr.2
      ≤ ∑ _dr ∈ S, chiUpper n m * ((m : ℝ) ^ 2 / (n : ℝ)) := Finset.sum_le_sum hterm_le
    _ = (S.card : ℝ) * (chiUpper n m * ((m : ℝ) ^ 2 / (n : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (m : ℝ) ^ 2) * (chiUpper n m * ((m : ℝ) ^ 2 / (n : ℝ))) :=
        mul_le_mul_of_nonneg_right (card_filter_Icc_prod_le hm1 _) (by positivity)
    _ = chiUpper n m * (4 * ((m : ℝ) ^ 4 / (n : ℝ))) := by ring

private lemma termT_le_chiUpper_mul_psi_mul_exp_polyQ {p q : unitInterval}
    (hpq : ((p : ℝ), (q : ℝ)) ∈ admissibleRegion) {n m d r : ℕ}
    (hm1 : 1 ≤ m) (h2m : 2 * m < n) (hrd : r ≤ d) (hdm : d ≤ m)
    {c : ℝ} (hcm : c * (m : ℝ) ≤ (r : ℝ)) :
    termT (Fin n) (Fin n) p q m d r ≤
      chiUpper n m * psiParam (p : ℝ) (q : ℝ) c m *
        Real.exp (polyQ (p : ℝ) (q : ℝ) n m d r + Real.log m + 1) := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  set P : ℝ := (p : ℝ)
  set Q : ℝ := (q : ℝ)
  have hrm : r ≤ m := hrd.trans hdm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchi_pos : 0 < chiUpper n m := chiUpper_pos_of_two_mul_lt h2m
  have hpsi_nn : 0 ≤ psiParam P Q c m := zero_le_one.trans (one_le_psiParam hpq c m)
  have htau_pos : 0 < tau P Q := tau_pos hp hq
  have hfact_pos : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  set E : ℝ :=
    (1 / tau P Q) ^
      ((1 - gammaParam P Q) * (d.choose 2 : ℝ) + gammaParam P Q * (r.choose 2 : ℝ))
  have hE_nn : 0 ≤ E := Real.rpow_nonneg (one_div_nonneg.mpr htau_pos.le) _
  have hc_d : (m.choose d : ℝ) ≤ (m : ℝ) ^ (m - d) := by exact_mod_cast choose_le_pow_sub hdm
  have hc_r : (m.choose r : ℝ) ≤ (m : ℝ) ^ (m - r) := by exact_mod_cast choose_le_pow_sub hrm
  have hd_d : (m.descFactorial d : ℝ) ≤ (m ! : ℝ) := by
    exact_mod_cast descFactorial_le_factorial m d
  have hfact_exp :
      (m ! : ℝ) ≤ Real.exp ((m : ℝ) * Real.log m - (m : ℝ) + Real.log m + 1) := by
    rw [← Real.exp_log hfact_pos]; exact Real.exp_le_exp.mpr (log_factorial_le m hm1)
  have hcomb :
      (m.choose d : ℝ) * (m.choose r : ℝ) * ((m.descFactorial d : ℝ) / (n : ℝ) ^ (d + r)) ≤
        (m : ℝ) ^ ((m - d) + (m - r)) *
          Real.exp ((m : ℝ) * Real.log m - (m : ℝ) + Real.log m + 1) / (n : ℝ) ^ (d + r) := by
    calc
      (m.choose d : ℝ) * (m.choose r : ℝ) * ((m.descFactorial d : ℝ) / (n : ℝ) ^ (d + r))
        ≤ (m : ℝ) ^ (m - d) * (m : ℝ) ^ (m - r) *
            (Real.exp ((m : ℝ) * Real.log m - (m : ℝ) + Real.log m + 1) /
              (n : ℝ) ^ (d + r)) := by
          gcongr; exact hd_d.trans hfact_exp
      _ = _ := by rw [pow_add]; ring
  have hexp_eq :
      (m : ℝ) ^ ((m - d) + (m - r)) *
          Real.exp ((m : ℝ) * Real.log m - (m : ℝ) + Real.log m + 1) / (n : ℝ) ^ (d + r) * E =
        Real.exp (polyQ P Q n m d r + Real.log m + 1) := by
    have hm_pow : (m : ℝ) ^ ((m - d) + (m - r)) =
        Real.exp ((((m - d) + (m - r) : ℕ) : ℝ) * Real.log m) := by
      conv_lhs => rw [← Real.exp_log hm_pos, ← Real.exp_nat_mul]
    have hn_pow : (n : ℝ) ^ (d + r) = Real.exp (((d + r : ℕ) : ℝ) * Real.log n) := by
      conv_lhs => rw [← Real.exp_log hn_pos, ← Real.exp_nat_mul]
    rw [hm_pow, hn_pow, show E = _ from inv_tau_rpow_eq_exp hp hq d r,
      ← Real.exp_add, ← Real.exp_sub, ← Real.exp_add, polyQ_def]
    congr 1; rw [Nat.cast_add, Nat.cast_sub hdm, Nat.cast_sub hrm, Nat.cast_add]; ring
  calc
    termT (Fin n) (Fin n) p q m d r
      ≤ chiUpper n m * psiParam P Q c m *
          ((m.choose d : ℝ) * (m.choose r : ℝ) *
            ((m.descFactorial d : ℝ) / (n : ℝ) ^ (d + r))) * E := by
        refine (termT_le_termupeq2 (Fintype.card_fin n) (Fintype.card_fin n)
          h2m hpq hrd hdm hcm).trans_eq ?_
        ring
    _ ≤ chiUpper n m * psiParam P Q c m *
          ((m : ℝ) ^ ((m - d) + (m - r)) *
            Real.exp ((m : ℝ) * Real.log m - (m : ℝ) + Real.log m + 1) /
            (n : ℝ) ^ (d + r)) * E := by gcongr
    _ = chiUpper n m * psiParam P Q c m * Real.exp (polyQ P Q n m d r + Real.log m + 1) := by
        rw [mul_assoc (chiUpper n m * psiParam P Q c m), hexp_eq]

private lemma polyQ_le_four_vertices {p q c : ℝ} (hpq : (p, q) ∈ admissibleRegion)
    {n m : ℕ} {x y : ℝ} (hycm : c * (m : ℝ) ≤ y) (hym1 : y ≤ (m : ℝ) - 1)
    (hyx : y ≤ x) (hxm : x ≤ (m : ℝ)) :
    polyQ p q n m x y ≤
      max
        (max (polyQ p q n m (c * m) (c * m)) (polyQ p q n m ((m : ℝ) - 1) ((m : ℝ) - 1)))
        (max (polyQ p q n m m (c * m)) (polyQ p q n m m ((m : ℝ) - 1))) := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  have hgam := half_lt_gammaParam_le_one hpq
  have hlam : 0 < lam p q := lam_pos hp hq
  have ha₁ : 0 ≤ (1 - gammaParam p q) / lam p q :=
    div_nonneg (sub_nonneg.mpr hgam.2) hlam.le
  have ha₂ : 0 ≤ gammaParam p q / lam p q := div_nonneg (by linarith [hgam.1]) hlam.le
  have ha_diag : 0 ≤ 1 / lam p q := one_div_nonneg.mpr hlam.le
  set K : ℝ := -(Real.log m + Real.log n)
  set C₀ : ℝ := 3 * (m : ℝ) * Real.log m - (m : ℝ)
  have hx_step : polyQ p q n m x y ≤ max (polyQ p q n m y y) (polyQ p q n m m y) := by
    have h := convex_binom_quad_le_max ha₁ K
      (C₀ + (gammaParam p q / lam p q) * (y * (y - 1) / 2) + K * y) hyx hxm
    convert h using 1
    · rw [polyQ_def]; dsimp [K, C₀]; ring
    · congr 1 <;> { rw [polyQ_def]; dsimp [K, C₀]; ring }
  have hyy_step : polyQ p q n m y y ≤
      max (polyQ p q n m (c * m) (c * m)) (polyQ p q n m ((m : ℝ) - 1) ((m : ℝ) - 1)) := by
    have h := convex_binom_quad_le_max ha_diag (2 * K) C₀ hycm hym1
    convert h using 1
    · rw [polyQ_def]; dsimp [K, C₀]; field_simp [hlam.ne']; ring
    · congr 1 <;> { rw [polyQ_def]; dsimp [K, C₀]; field_simp [hlam.ne']; ring }
  have hmy_step : polyQ p q n m m y ≤
      max (polyQ p q n m m (c * m)) (polyQ p q n m m ((m : ℝ) - 1)) := by
    have h := convex_binom_quad_le_max ha₂ K
      (C₀ + ((1 - gammaParam p q) / lam p q) * ((m : ℝ) * ((m : ℝ) - 1) / 2) + K * (m : ℝ))
      hycm hym1
    convert h using 1
    · rw [polyQ_def]; dsimp [K, C₀]; ring
    · congr 1 <;> { rw [polyQ_def]; dsimp [K, C₀]; ring }
  exact hx_step.trans (max_le (hyy_step.trans (le_max_left _ _))
    (hmy_step.trans (le_max_right _ _)))

private lemma polyQ_m_sub_one_le {p q : ℝ} (hlam : 0 < lam p q) {n m : ℕ} (hm1 : 1 ≤ m)
    (hlog :
      (m : ℝ) / (4 * lam p q) + (1 / 2) * Real.log m - 1 / 2 - 1 / (4 * lam p q) < Real.log n) :
    polyQ p q n m m ((m : ℝ) - 1) ≤
      (m : ℝ) *
        (-((4 * gammaParam p q - 1) / (4 * lam p q)) +
          (3 / 2 : ℝ) * (Real.log m / (m : ℝ)) +
          (gammaParam p q / lam p q - 1 / 2 - 1 / (4 * lam p q)) * (1 / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
  have h2m1 : 0 ≤ 2 * (m : ℝ) - 1 := by linarith
  set B : ℝ := (m : ℝ) / (4 * lam p q) + (1 / 2) * Real.log m - 1 / 2 - 1 / (4 * lam p q)
  have hstep :
      polyQ p q n m m ((m : ℝ) - 1) ≤
        (3 * (m : ℝ) - (m : ℝ) - ((m : ℝ) - 1)) * Real.log m - (m : ℝ) -
          (2 * (m : ℝ) - 1) * B +
          ((1 - gammaParam p q) / lam p q) * ((m : ℝ) * ((m : ℝ) - 1) / 2) +
          (gammaParam p q / lam p q) * (((m : ℝ) - 1) * ((m : ℝ) - 1 - 1) / 2) := by
    rw [polyQ_def, show (m : ℝ) + ((m : ℝ) - 1) = 2 * (m : ℝ) - 1 by ring]
    linarith [mul_le_mul_of_nonneg_left hlog.le h2m1]
  refine hstep.trans_eq ?_
  dsimp [B]
  field_simp [hm_pos.ne', hlam.ne']
  ring

private lemma polyQ_sub_one_diag_le {p q : ℝ} (hlam : 0 < lam p q) {n m : ℕ} (hm1 : 1 ≤ m)
    (hlog :
      (m : ℝ) / (4 * lam p q) + (1 / 2) * Real.log m - 1 / 2 - 1 / (4 * lam p q) < Real.log n) :
    polyQ p q n m ((m : ℝ) - 1) ((m : ℝ) - 1) ≤
      (m : ℝ) *
        (-(1 / (2 * lam p q)) +
          3 * (Real.log m / (m : ℝ)) +
          (1 / (2 * lam p q) - 1) * (1 / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
  have h2m2 : 0 ≤ 2 * ((m : ℝ) - 1) := by linarith
  set B : ℝ := (m : ℝ) / (4 * lam p q) + (1 / 2) * Real.log m - 1 / 2 - 1 / (4 * lam p q)
  have hstep :
      polyQ p q n m ((m : ℝ) - 1) ((m : ℝ) - 1) ≤
        (3 * (m : ℝ) - ((m : ℝ) - 1) - ((m : ℝ) - 1)) * Real.log m - (m : ℝ) -
          2 * ((m : ℝ) - 1) * B +
          ((1 - gammaParam p q) / lam p q) * (((m : ℝ) - 1) * ((m : ℝ) - 1 - 1) / 2) +
          (gammaParam p q / lam p q) * (((m : ℝ) - 1) * ((m : ℝ) - 1 - 1) / 2) := by
    rw [polyQ_def, show ((m : ℝ) - 1) + ((m : ℝ) - 1) = 2 * ((m : ℝ) - 1) by ring]
    linarith [mul_le_mul_of_nonneg_left hlog.le h2m2]
  refine hstep.trans_eq ?_
  dsimp [B]
  field_simp [hm_pos.ne', hlam.ne']
  ring

private lemma polyQ_cm_diag_eq {p q : ℝ} (hlam : 0 < lam p q) (c : ℝ) {n m : ℕ} (hm1 : 1 ≤ m) :
    polyQ p q n m (c * m) (c * m) =
      (m : ℝ) ^ 2 *
        ((3 - 2 * c) * (Real.log m / (m : ℝ)) - 1 / (m : ℝ) -
          2 * c * (Real.log n / (m : ℝ)) +
          (1 / (2 * lam p q)) * c * (c - 1 / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  rw [polyQ_def]
  field_simp [hm_pos.ne', hlam.ne']
  ring

private lemma polyQ_m_cm_eq {p q : ℝ} (hlam : 0 < lam p q) (c : ℝ) {n m : ℕ} (hm1 : 1 ≤ m) :
    polyQ p q n m m (c * m) =
      (m : ℝ) ^ 2 *
        ((2 - c) * (Real.log m / (m : ℝ)) - 1 / (m : ℝ) -
          (1 + c) * (Real.log n / (m : ℝ)) +
          ((1 - gammaParam p q) / (2 * lam p q)) * (1 - 1 / (m : ℝ)) +
          (gammaParam p q / (2 * lam p q)) * c * (c - 1 / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  rw [polyQ_def]
  field_simp [hm_pos.ne', hlam.ne']
  ring

private lemma eventually_polyQ_four_vertices_le {p q c : ℝ} (hpq : (p, q) ∈ admissibleRegion)
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) {C : ℕ → ℝ} (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    ∃ C₂ > 0, ∀ᶠ n : ℕ in atTop,
      let m := commonLowerSeq p q C n
      Real.log m + 1 ≤ (1 / 2 : ℝ) * C₂ * (m : ℝ) ∧
        polyQ p q n m (c * m) (c * m) ≤ -(3 / 2 : ℝ) * C₂ * (m : ℝ) ∧
        polyQ p q n m ((m : ℝ) - 1) ((m : ℝ) - 1) ≤ -(3 / 2 : ℝ) * C₂ * (m : ℝ) ∧
        polyQ p q n m m (c * m) ≤ -(3 / 2 : ℝ) * C₂ * (m : ℝ) ∧
        polyQ p q n m m ((m : ℝ) - 1) ≤ -(3 / 2 : ℝ) * C₂ * (m : ℝ) := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  have hlam : 0 < lam p q := lam_pos hp hq
  have hgam := half_lt_gammaParam_le_one hpq
  have hm_coe_top : Tendsto (fun n : ℕ ↦ (commonLowerSeq p q C n : ℝ)) atTop atTop :=
    tendsto_floor_mStar_coe_atTop hlam hC_div
  obtain ⟨hlogn_div, hlogm_div, hinv_m⟩ := tendsto_log_div_commonLowerSeq hlam hC_div
  let C₂ : ℝ := min ((4 * gammaParam p q - 1) / (8 * lam p q)) (1 / (4 * lam p q))
  have hC₂_pos : 0 < C₂ :=
    lt_min (div_pos (by linarith [hgam.1]) (by positivity)) (by positivity)
  refine ⟨C₂, hC₂_pos, ?_⟩
  have htail_log :
      Tendsto (fun n : ℕ ↦ (Real.log (commonLowerSeq p q C n) + 1) /
        (commonLowerSeq p q C n : ℝ)) atTop (𝓝 0) := by
    simpa [add_div] using hlogm_div.add hinv_m
  have hq1_lim :
      Tendsto
        (fun n : ℕ ↦
          let m := commonLowerSeq p q C n;
          -((4 * gammaParam p q - 1) / (4 * lam p q)) +
            (3 / 2 : ℝ) * (Real.log m / (m : ℝ)) +
            (gammaParam p q / lam p q - 1 / 2 - 1 / (4 * lam p q)) * (1 / (m : ℝ)))
        atTop (𝓝 (-((4 * gammaParam p q - 1) / (4 * lam p q)))) := by
    simpa using (tendsto_const_nhds.add (hlogm_div.const_mul (3 / 2 : ℝ))).add
      (hinv_m.const_mul (gammaParam p q / lam p q - 1 / 2 - 1 / (4 * lam p q)))
  have hq1_lt : -((4 * gammaParam p q - 1) / (4 * lam p q)) < -(3 / 2 : ℝ) * C₂ := by
    have hle : C₂ ≤ (4 * gammaParam p q - 1) / (8 * lam p q) := min_le_left _ _
    have h2 : (4 * gammaParam p q - 1) / (4 * lam p q) =
        2 * ((4 * gammaParam p q - 1) / (8 * lam p q)) := by ring
    linarith [hle, h2, hC₂_pos]
  have hq2_lim :
      Tendsto
        (fun n : ℕ ↦
          let m := commonLowerSeq p q C n;
          -(1 / (2 * lam p q)) + 3 * (Real.log m / (m : ℝ)) +
            (1 / (2 * lam p q) - 1) * (1 / (m : ℝ)))
        atTop (𝓝 (-(1 / (2 * lam p q)))) := by
    simpa using (tendsto_const_nhds.add (hlogm_div.const_mul 3)).add
      (hinv_m.const_mul (1 / (2 * lam p q) - 1))
  have hq2_lt : -(1 / (2 * lam p q)) < -(3 / 2 : ℝ) * C₂ := by
    have hle : C₂ ≤ 1 / (4 * lam p q) := min_le_right _ _
    have h2 : 1 / (2 * lam p q) = 2 * (1 / (4 * lam p q)) := by ring
    linarith [hle, h2, hC₂_pos]
  let α₃ : ℝ := c * (1 - c) / (2 * lam p q)
  have hα₃_pos : 0 < α₃ := div_pos (mul_pos hc.1 (sub_pos.mpr hc.2)) (by positivity)
  have hq3_lim :
      Tendsto
        (fun n : ℕ ↦
          let m := commonLowerSeq p q C n
          (3 - 2 * c) * (Real.log m / (m : ℝ)) - 1 / (m : ℝ) -
            2 * c * (Real.log n / (m : ℝ)) +
            (1 / (2 * lam p q)) * c * (c - 1 / (m : ℝ)))
        atTop (𝓝 (-α₃)) := by
    have h := (((hlogm_div.const_mul (3 - 2 * c)).sub hinv_m).sub
      (hlogn_div.const_mul (2 * c))).add
      (((tendsto_const_nhds (x := c)).sub hinv_m).const_mul ((1 / (2 * lam p q)) * c))
    convert h using 2; dsimp [α₃]; field_simp [hlam.ne']; ring
  let α₄ : ℝ := (1 - c) * (2 * gammaParam p q * (1 + c) - 1) / (4 * lam p q)
  have hα₄_pos : 0 < α₄ := by
    have h1c : 0 < 1 - c := sub_pos.mpr hc.2
    have h2g : 0 < 2 * gammaParam p q * (1 + c) - 1 := by nlinarith [hc.1, hgam.1]
    exact div_pos (mul_pos h1c h2g) (by positivity)
  have hq4_lim :
      Tendsto
        (fun n : ℕ ↦
          let m := commonLowerSeq p q C n
          (2 - c) * (Real.log m / (m : ℝ)) - 1 / (m : ℝ) -
            (1 + c) * (Real.log n / (m : ℝ)) +
            ((1 - gammaParam p q) / (2 * lam p q)) * (1 - 1 / (m : ℝ)) +
            (gammaParam p q / (2 * lam p q)) * c * (c - 1 / (m : ℝ)))
        atTop (𝓝 (-α₄)) := by
    have h := ((((hlogm_div.const_mul (2 - c)).sub hinv_m).sub
      (hlogn_div.const_mul (1 + c))).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_m).const_mul
        ((1 - gammaParam p q) / (2 * lam p q)))).add
      (((tendsto_const_nhds (x := c)).sub hinv_m).const_mul
        ((gammaParam p q / (2 * lam p q)) * c))
    convert h using 2; dsimp [α₄]; field_simp [hlam.ne']; ring
  filter_upwards [eventually_one_le_commonLowerSeq hlam hC_top hC_div,
    eventually_log_gt_linear_add_commonLowerSeq hlam hC_top hC_div,
    hm_coe_top.eventually_ge_atTop (max (3 * C₂ / α₃) (3 * C₂ / α₄)),
    htail_log.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2) * C₂)),
    hq1_lim.eventually (gt_mem_nhds hq1_lt),
    hq2_lim.eventually (gt_mem_nhds hq2_lt),
    hq3_lim.eventually (gt_mem_nhds (by linarith : -α₃ < -(α₃ / 2))),
    hq4_lim.eventually (gt_mem_nhds (by linarith : -α₄ < -(α₄ / 2)))]
    with n hm1 hlog_gt hm_large htail_lt hq1 hq2 hq3 hq4
  set m := commonLowerSeq p q C n
  dsimp only at hq1 hq2 hq3 hq4 ⊢
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  refine ⟨by linarith [(div_lt_iff₀ hm_pos).mp htail_lt], ?_, ?_, ?_, ?_⟩
  · have hM3 : 3 * C₂ / α₃ ≤ (m : ℝ) := le_trans (le_max_left _ _) hm_large
    have hmul := mul_le_mul_of_nonneg_left hM3 (half_pos hα₃_pos).le
    have hlhs : (α₃ / 2) * (3 * C₂ / α₃) = (3 / 2 : ℝ) * C₂ := by field_simp [hα₃_pos.ne']
    have hαM : (3 / 2 : ℝ) * C₂ * (m : ℝ) ≤ (α₃ / 2) * (m : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_right (hlhs ▸ hmul) hm_pos.le).trans_eq (by ring)
    have hlt : polyQ p q n m (c * m) (c * m) < (m : ℝ) ^ 2 * (-(α₃ / 2)) := by
      rw [polyQ_cm_diag_eq hlam c hm1]
      exact mul_lt_mul_of_pos_left hq3 (sq_pos_of_pos hm_pos)
    linarith [hlt, hαM, show (m : ℝ) ^ 2 * (-(α₃ / 2)) = -((α₃ / 2) * (m : ℝ) ^ 2) by ring]
  · exact (polyQ_sub_one_diag_le hlam hm1 hlog_gt).trans
      ((mul_lt_mul_of_pos_left hq2 hm_pos).le.trans_eq (by ring))
  · have hM4 : 3 * C₂ / α₄ ≤ (m : ℝ) := le_trans (le_max_right _ _) hm_large
    have hmul := mul_le_mul_of_nonneg_left hM4 (half_pos hα₄_pos).le
    have hlhs : (α₄ / 2) * (3 * C₂ / α₄) = (3 / 2 : ℝ) * C₂ := by field_simp [hα₄_pos.ne']
    have hαM : (3 / 2 : ℝ) * C₂ * (m : ℝ) ≤ (α₄ / 2) * (m : ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_right (hlhs ▸ hmul) hm_pos.le).trans_eq (by ring)
    have hlt : polyQ p q n m m (c * m) < (m : ℝ) ^ 2 * (-(α₄ / 2)) := by
      rw [polyQ_m_cm_eq hlam c hm1]
      exact mul_lt_mul_of_pos_left hq4 (sq_pos_of_pos hm_pos)
    linarith [hlt, hαM, show (m : ℝ) ^ 2 * (-(α₄ / 2)) = -((α₄ / 2) * (m : ℝ) ^ 2) by ring]
  · exact (polyQ_m_sub_one_le hlam hm1 hlog_gt).trans
      ((mul_lt_mul_of_pos_left hq1 hm_pos).le.trans_eq (by ring))

/-- Large-`r` vanishing sum
`\lim_{n \to \infty} \sum_{c m \le r \le d,\, (d, r) \ne (m, m)} \mathsf{T}_{d,r} = 0`
along `commonLowerSeq`. -/
theorem tendsto_sum_termT_large_r_zero {p q : unitInterval}
    (hpq : ((p : ℝ), (q : ℝ)) ∈ admissibleRegion) {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    {C : ℕ → ℝ} (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
        ∑ dr ∈ (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter
            (fun dr ↦ c * (m : ℝ) ≤ (dr.2 : ℝ) ∧ dr.2 ≤ dr.1 ∧ dr ≠ (m, m)),
          termT (Fin n) (Fin n) p q m dr.1 dr.2)
      atTop (𝓝 0) := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  have hlam : 0 < lam (p : ℝ) (q : ℝ) := lam_pos hp hq
  have hm_top := tendsto_commonLowerSeq_atTop hlam hC_div
  have hm_log := isBigO_commonLowerSeq_log hlam hC_div
  obtain ⟨C₂, hC₂_pos, hQ_ev⟩ := eventually_polyQ_four_vertices_le hpq hc hC_top hC_div
  have hexp_decay :
      Tendsto
        (fun n : ℕ ↦
          let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
          4 * ((m : ℝ) ^ 2 * (Real.exp (-C₂)) ^ m))
        atTop (𝓝 0) := by
    have hlt1 : Real.exp (-C₂) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h0 := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (Real.exp_pos (-C₂)).le hlt1).comp
      hm_top
    simpa [Function.comp_def] using h0.const_mul 4
  have hupp_lim :
      Tendsto
        (fun n : ℕ ↦
          let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
          chiUpper n m * psiParam (p : ℝ) (q : ℝ) c m *
            (4 * ((m : ℝ) ^ 2 * (Real.exp (-C₂)) ^ m)))
        atTop (𝓝 0) := by
    simpa using ((tendsto_chiUpper_one hm_log).mul
      ((tendsto_psiParam_one hpq hc.1).comp hm_top)).mul hexp_decay
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp_lim
    (Eventually.of_forall fun n ↦
      Finset.sum_nonneg fun dr _ ↦ termT_nonneg (Fin n) (Fin n) p q _ dr.1 dr.2) ?_
  filter_upwards [eventually_one_le_commonLowerSeq hlam hC_top hC_div,
    eventually_two_mul_lt_of_isBigO_log hm_log, hQ_ev]
    with n hm1 h2m ⟨htail_bound, hQ_cc, hQ_m1m1, hQ_mc, hQ_mm1⟩
  set m := commonLowerSeq (p : ℝ) (q : ℝ) C n
  dsimp only
  have hchi_pos : 0 < chiUpper n m := chiUpper_pos_of_two_mul_lt h2m
  have hpsi_nn : 0 ≤ psiParam (p : ℝ) (q : ℝ) c m :=
    zero_le_one.trans (one_le_psiParam hpq c m)
  have hexp_pow : Real.exp (-C₂ * (m : ℝ)) = (Real.exp (-C₂)) ^ m := by
    rw [show -C₂ * (m : ℝ) = (m : ℝ) * (-C₂) by ring, Real.exp_nat_mul]
  let S := (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter
    (fun dr ↦ c * (m : ℝ) ≤ (dr.2 : ℝ) ∧ dr.2 ≤ dr.1 ∧ dr ≠ (m, m))
  have hterm_le : ∀ dr ∈ S,
      termT (Fin n) (Fin n) p q m dr.1 dr.2 ≤
        chiUpper n m * psiParam (p : ℝ) (q : ℝ) c m * (Real.exp (-C₂)) ^ m := by
    intro dr hdr
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdr
    rcases hdr with ⟨⟨⟨_, hdm⟩, ⟨_, _⟩⟩, hrcm, hrd, hne⟩
    have hrm1 : dr.2 ≤ m - 1 := by
      rcases eq_or_ne dr.2 m with _ | _
      · exfalso; apply hne; ext <;> omega
      · omega
    have hrm1_real : (dr.2 : ℝ) ≤ (m : ℝ) - 1 := by
      have hcast : (dr.2 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hrm1
      rwa [Nat.cast_sub hm1, Nat.cast_one] at hcast
    have hpoly_le : polyQ (p : ℝ) (q : ℝ) n m dr.1 dr.2 ≤ -(3 / 2 : ℝ) * C₂ * (m : ℝ) := by
      refine (polyQ_le_four_vertices hpq hrcm hrm1_real
        (by exact_mod_cast hrd) (by exact_mod_cast hdm)).trans ?_
      exact max_le (max_le hQ_cc hQ_m1m1) (max_le hQ_mc hQ_mm1)
    have htot_le : polyQ (p : ℝ) (q : ℝ) n m dr.1 dr.2 + Real.log m + 1 ≤ -C₂ * (m : ℝ) := by
      linarith [hpoly_le, htail_bound]
    calc
      termT (Fin n) (Fin n) p q m dr.1 dr.2
        ≤ chiUpper n m * psiParam (p : ℝ) (q : ℝ) c m *
            Real.exp (polyQ (p : ℝ) (q : ℝ) n m dr.1 dr.2 + Real.log m + 1) :=
          termT_le_chiUpper_mul_psi_mul_exp_polyQ hpq hm1 h2m hrd hdm hrcm
      _ ≤ chiUpper n m * psiParam (p : ℝ) (q : ℝ) c m * Real.exp (-C₂ * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htot_le)
            (mul_nonneg hchi_pos.le hpsi_nn)
      _ = chiUpper n m * psiParam (p : ℝ) (q : ℝ) c m * (Real.exp (-C₂)) ^ m := by
          rw [hexp_pow]
  calc
    ∑ dr ∈ S, termT (Fin n) (Fin n) p q m dr.1 dr.2
      ≤ ∑ _dr ∈ S, chiUpper n m * psiParam (p : ℝ) (q : ℝ) c m * (Real.exp (-C₂)) ^ m :=
        Finset.sum_le_sum hterm_le
    _ = (S.card : ℝ) *
          (chiUpper n m * psiParam (p : ℝ) (q : ℝ) c m * (Real.exp (-C₂)) ^ m) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * (m : ℝ) ^ 2) *
          (chiUpper n m * psiParam (p : ℝ) (q : ℝ) c m * (Real.exp (-C₂)) ^ m) :=
        mul_le_mul_of_nonneg_right (card_filter_Icc_prod_le hm1 _) (by positivity)
    _ = chiUpper n m * psiParam (p : ℝ) (q : ℝ) c m *
          (4 * ((m : ℝ) ^ 2 * (Real.exp (-C₂)) ^ m)) := by ring

/-- Strict large-`r` vanishing sum
`\lim_{n \to \infty} \sum_{c m < r,\, r \le d,\, (d, r) \ne (m, m)} \mathsf{T}_{d,r} = 0`
matching the strict cutoff in `sum_termT_five_way_split`. -/
theorem tendsto_sum_termT_strict_large_r_zero {p q : unitInterval}
    (hpq : ((p : ℝ), (q : ℝ)) ∈ admissibleRegion) {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    {C : ℕ → ℝ} (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
        ∑ dr ∈ (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter
            (fun dr ↦ c * (m : ℝ) < (dr.2 : ℝ) ∧ dr.2 ≤ dr.1 ∧ dr ≠ (m, m)),
          termT (Fin n) (Fin n) p q m dr.1 dr.2)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_sum_termT_large_r_zero hpq hc hC_top hC_div)
    (Eventually.of_forall fun n ↦
      Finset.sum_nonneg fun dr _ ↦ termT_nonneg (Fin n) (Fin n) p q _ dr.1 dr.2)
    (Eventually.of_forall fun n ↦ ?_)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    fun dr _ _ ↦ termT_nonneg (Fin n) (Fin n) p q _ dr.1 dr.2
  intro dr hdr
  simp only [Finset.mem_filter] at hdr ⊢
  exact ⟨hdr.1, hdr.2.1.le, hdr.2.2⟩

/-- Combined lower-triangle vanishing sum
`\lim_{n \to \infty} \sum_{r \le d,\, (d, r) \ne (0, 0)} \mathsf{T}_{d,r} = 0` along
`commonLowerSeq`. -/
theorem tendsto_sum_termT_r_le_d_zero {p q : unitInterval}
    (hpq : ((p : ℝ), (q : ℝ)) ∈ admissibleRegion) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
        ∑ dr ∈ (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter
            (fun dr ↦ dr.2 ≤ dr.1 ∧ dr ≠ (0, 0)),
          termT (Fin n) (Fin n) p q m dr.1 dr.2)
      atTop (𝓝 0) := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  have hlam : 0 < lam (p : ℝ) (q : ℝ) := lam_pos hp hq
  have hc_half : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hsum_lim :
      Tendsto
        (fun n : ℕ ↦
          let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
          termT (Fin n) (Fin n) p q m m m +
            (∑ dr ∈ (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter
                (fun dr ↦ dr.2 ≤ dr.1 ∧ (dr.2 : ℝ) ≤ (1 / 2 : ℝ) * (m : ℝ) ∧ dr ≠ (0, 0)),
              termT (Fin n) (Fin n) p q m dr.1 dr.2) +
            (∑ dr ∈ (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter
                (fun dr ↦ (1 / 2 : ℝ) * (m : ℝ) < (dr.2 : ℝ) ∧ dr.2 ≤ dr.1 ∧ dr ≠ (m, m)),
              termT (Fin n) (Fin n) p q m dr.1 dr.2))
        atTop (𝓝 0) := by
    simpa using ((tendsto_termT_diag_m_zero hpq hC_top hC_div).add
      (tendsto_sum_termT_small_r_zero hpq hc_half hC_top hC_div)).add
      (tendsto_sum_termT_strict_large_r_zero hpq hc_half hC_top hC_div)
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_one_le_commonLowerSeq hlam hC_top hC_div] with n hm1
  set m := commonLowerSeq (p : ℝ) (q : ℝ) C n
  let B := Finset.Icc 0 m ×ˢ Finset.Icc 0 m
  let f : ℕ × ℕ → ℝ := fun dr ↦ termT (Fin n) (Fin n) p q m dr.1 dr.2
  have hsplit := sum_termT_five_way_split (Fin n) (Fin n) p q hm1 hc_half.1 hc_half.2
  have htot :
      ∑ d ∈ Finset.Icc 0 m, ∑ r ∈ Finset.Icc 0 m, f (d, r) =
        f (0, 0) +
          (∑ dr ∈ B.filter (fun dr ↦ dr.2 ≤ dr.1 ∧ dr ≠ (0, 0)), f dr) +
          (∑ dr ∈ B.filter (fun dr ↦ dr.1 < dr.2), f dr) := by
    rw [← Finset.sum_product]
    have h1 : ∑ dr ∈ B, f dr =
        (∑ dr ∈ B.filter (fun dr ↦ dr.2 ≤ dr.1), f dr) +
          (∑ dr ∈ B.filter (fun dr ↦ dr.1 < dr.2), f dr) := by
      rw [← Finset.sum_filter_add_sum_filter_not B (fun dr ↦ dr.2 ≤ dr.1)]
      congr 2; ext dr; simp [not_le]
    have h00 : (0, 0) ∈ B.filter (fun dr ↦ dr.2 ≤ dr.1) := by simp [B]
    have h2 : ∑ dr ∈ B.filter (fun dr ↦ dr.2 ≤ dr.1), f dr =
        f (0, 0) + ∑ dr ∈ B.filter (fun dr ↦ dr.2 ≤ dr.1 ∧ dr ≠ (0, 0)), f dr := by
      rw [← Finset.add_sum_erase _ f h00]
      congr 2; ext dr; simp only [Finset.mem_erase, Finset.mem_filter]; tauto
    rw [h1, h2, add_assoc]
  dsimp [f, B] at htot ⊢
  linarith [hsplit, htot]

/-- Upper-triangle vanishing sum
`\lim_{n \to \infty} \sum_{d \le r,\, (d, r) \ne (0, 0)} \mathsf{T}_{d,r} = 0` along
`commonLowerSeq`, deduced via `(p, q) ↔ (q, p)` swap symmetry. -/
theorem tendsto_sum_termT_d_le_r_zero {p q : unitInterval}
    (hpq : ((p : ℝ), (q : ℝ)) ∈ admissibleRegion) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
        ∑ dr ∈ (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter
            (fun dr ↦ dr.1 ≤ dr.2 ∧ dr ≠ (0, 0)),
          termT (Fin n) (Fin n) p q m dr.1 dr.2)
      atTop (𝓝 0) := by
  have hqp : ((q : ℝ), (p : ℝ)) ∈ admissibleRegion := admissibleRegion_symm.mp hpq
  refine (tendsto_sum_termT_r_le_d_zero hqp hC_top hC_div).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hm_symm := commonLowerSeq_symm hpq C hn1
  dsimp only
  rw [← hm_symm]
  set m := commonLowerSeq (p : ℝ) (q : ℝ) C n
  refine Finset.sum_bij (fun dr _ ↦ (dr.2, dr.1))
    (fun dr hdr ↦ ?_)
    (fun dr₁ _ dr₂ _ heq ↦ Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
    (fun dr' hdr' ↦ ⟨(dr'.2, dr'.1), ?_, Prod.ext rfl rfl⟩)
    fun dr _ ↦ (termT_symm (Fin n) (Fin n) p q m dr.2 dr.1).symm
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdr ⊢
    refine ⟨⟨hdr.1.2, hdr.1.1⟩, hdr.2.1, ?_⟩
    intro h0; apply hdr.2.2; ext <;> simp_all
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdr' ⊢
    refine ⟨⟨hdr'.1.2, hdr'.1.1⟩, hdr'.2.1, ?_⟩
    intro h0; apply hdr'.2.2; ext <;> simp_all

/-- Strict upper-triangle vanishing sum
`\lim_{n \to \infty} \sum_{d < r} \mathsf{T}_{d,r} = 0` along `commonLowerSeq`. -/
theorem tendsto_sum_termT_d_lt_r_zero {p q : unitInterval}
    (hpq : ((p : ℝ), (q : ℝ)) ∈ admissibleRegion) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
        ∑ dr ∈ (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter (fun dr ↦ dr.1 < dr.2),
          termT (Fin n) (Fin n) p q m dr.1 dr.2)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_sum_termT_d_le_r_zero hpq hC_top hC_div)
    (Eventually.of_forall fun n ↦
      Finset.sum_nonneg fun dr _ ↦ termT_nonneg (Fin n) (Fin n) p q _ dr.1 dr.2)
    (Eventually.of_forall fun n ↦ ?_)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    fun dr _ _ ↦ termT_nonneg (Fin n) (Fin n) p q _ dr.1 dr.2
  intro dr hdr
  simp only [Finset.mem_filter] at hdr ⊢
  refine ⟨hdr.1, hdr.2.le, ?_⟩
  rintro rfl; exact lt_irrefl 0 hdr.2

/-- Complete five-part asymptotic estimate for the normalized second-moment summands
`\mathsf{T}_{d,r}` along `commonLowerSeq`. -/
theorem prop_allterms {p q : unitInterval}
    (hpq : ((p : ℝ), (q : ℝ)) ∈ admissibleRegion) {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    {C : ℕ → ℝ} (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Filter.limsup
        (fun n : ℕ ↦
          termT (Fin n) (Fin n) p q (commonLowerSeq (p : ℝ) (q : ℝ) C n) 0 0)
        atTop ≤ 1 ∧
      Tendsto
        (fun n : ℕ ↦
          let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
          termT (Fin n) (Fin n) p q m m m)
        atTop (𝓝 0) ∧
      Tendsto
        (fun n : ℕ ↦
          let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
          ∑ dr ∈ (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter
              (fun dr ↦ dr.2 ≤ dr.1 ∧ (dr.2 : ℝ) ≤ c * (m : ℝ) ∧ dr ≠ (0, 0)),
            termT (Fin n) (Fin n) p q m dr.1 dr.2)
        atTop (𝓝 0) ∧
      Tendsto
        (fun n : ℕ ↦
          let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
          ∑ dr ∈ (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter
              (fun dr ↦ c * (m : ℝ) ≤ (dr.2 : ℝ) ∧ dr.2 ≤ dr.1 ∧ dr ≠ (m, m)),
            termT (Fin n) (Fin n) p q m dr.1 dr.2)
        atTop (𝓝 0) ∧
      Tendsto
        (fun n : ℕ ↦
          let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
          ∑ dr ∈ (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter
              (fun dr ↦ dr.1 ≤ dr.2 ∧ dr ≠ (0, 0)),
            termT (Fin n) (Fin n) p q m dr.1 dr.2)
        atTop (𝓝 0) :=
  ⟨limsup_termT_zero_zero_le_one hpq hC_div,
    tendsto_termT_diag_m_zero hpq hC_top hC_div,
    tendsto_sum_termT_small_r_zero hpq hc hC_top hC_div,
    tendsto_sum_termT_large_r_zero hpq hc hC_top hC_div,
    tendsto_sum_termT_d_le_r_zero hpq hC_top hC_div⟩

end FiveRegionBounds

/-! ### 4. Second-moment ratio convergence along `commonLowerSeq` -/

section SecondMomentRatio

private lemma prob_real_le_one_terms {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (s : Set Ω) :
    P.real s ≤ 1 := by
  rw [MeasureTheory.measureReal_def]
  calc
    (P s).toReal ≤ (P Set.univ).toReal :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono (Set.subset_univ s))
    _ = 1 := by simp

/-- Second-moment ratio convergence
`\lim_{n \to \infty} \mathbb{E}[N^2] / (\mathbb{E}[N])^2 = 1` for `partialIsoCount` along
`commonLowerSeq`. -/
theorem tendsto_second_moment_ratio_partialIsoCount_one {p q : unitInterval}
    (hpq : ((p : ℝ), (q : ℝ)) ∈ admissibleRegion) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Tendsto
      (fun n : ℕ ↦
        let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
        (∫ z, (partialIsoCount (Fin n) (Fin n) m z : ℝ) ^ 2
            ∂(pairGraphMeasure (Fin n) (Fin n) p q)) /
          (∫ z, (partialIsoCount (Fin n) (Fin n) m z : ℝ)
            ∂(pairGraphMeasure (Fin n) (Fin n) p q)) ^ 2)
      atTop (𝓝 1) := by
  rcases mem_admissibleRegion_iff.mp hpq with ⟨hp, hq, _⟩
  have hlam : 0 < lam (p : ℝ) (q : ℝ) := lam_pos hp hq
  have hm_log := isBigO_commonLowerSeq_log hlam hC_div
  have hc_half : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hupp_lim :
      Tendsto
        (fun n : ℕ ↦
          let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
          chiUpper n m + termT (Fin n) (Fin n) p q m m m +
            (∑ dr ∈ (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter
                (fun dr ↦ dr.2 ≤ dr.1 ∧ (dr.2 : ℝ) ≤ (1 / 2 : ℝ) * (m : ℝ) ∧ dr ≠ (0, 0)),
              termT (Fin n) (Fin n) p q m dr.1 dr.2) +
            (∑ dr ∈ (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter
                (fun dr ↦ (1 / 2 : ℝ) * (m : ℝ) < (dr.2 : ℝ) ∧ dr.2 ≤ dr.1 ∧ dr ≠ (m, m)),
              termT (Fin n) (Fin n) p q m dr.1 dr.2) +
            (∑ dr ∈ (Finset.Icc 0 m ×ˢ Finset.Icc 0 m).filter (fun dr ↦ dr.1 < dr.2),
              termT (Fin n) (Fin n) p q m dr.1 dr.2))
        atTop (𝓝 1) := by
    simpa using ((((tendsto_chiUpper_one hm_log).add
      (tendsto_termT_diag_m_zero hpq hC_top hC_div)).add
      (tendsto_sum_termT_small_r_zero hpq hc_half hC_top hC_div)).add
      (tendsto_sum_termT_strict_large_r_zero hpq hc_half hC_top hC_div)).add
      (tendsto_sum_termT_d_lt_r_zero hpq hC_top hC_div)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp_lim ?_ ?_
  · filter_upwards [eventually_two_mul_lt_of_isBigO_log hm_log] with n h2m
    set m := commonLowerSeq (p : ℝ) (q : ℝ) C n
    let Pμ := pairGraphMeasure (Fin n) (Fin n) p q
    have hmn : m ≤ n := by omega
    have hcard_pos : 0 < Fintype.card (PartialInj (Fin n) (Fin n) m) := by
      rw [card_partialInj, Fintype.card_fin]
      exact Nat.mul_pos (Nat.choose_pos hmn) (Nat.descFactorial_pos.mpr hmn)
    have hE_pos : 0 < ∫ z, (partialIsoCount (Fin n) (Fin n) m z : ℝ) ∂Pμ := by
      rw [integral_partialIsoCount_eq]
      have htau_pos : 0 < tau (p : ℝ) (q : ℝ) := tau_pos hp hq
      positivity
    have hE2_ge :
        ∫ z, (partialIsoCount (Fin n) (Fin n) m z : ℝ) ∂Pμ ≤
          ∫ z, (partialIsoCount (Fin n) (Fin n) m z : ℝ) ^ 2 ∂Pμ := by
      refine integral_mono (Integrable.of_finite) (Integrable.of_finite) fun z ↦ ?_
      exact_mod_cast Nat.le_self_pow two_ne_zero (partialIsoCount (Fin n) (Fin n) m z)
    have hE2_pos : 0 < ∫ z, (partialIsoCount (Fin n) (Fin n) m z : ℝ) ^ 2 ∂Pμ :=
      lt_of_lt_of_le hE_pos hE2_ge
    have hpz := (second_moment_pos_le_prob Pμ (fun _ ↦ Nat.cast_nonneg _) hE_pos).trans
      (prob_real_le_one_terms Pμ _)
    rw [div_le_one hE2_pos] at hpz
    exact (one_le_div (pow_pos hE_pos 2)).mpr hpz
  · filter_upwards [eventually_one_le_commonLowerSeq hlam hC_top hC_div,
      eventually_two_mul_lt_of_isBigO_log hm_log,
      eventually_termT_zero_zero_le_chiUpper hpq hC_div] with n hm1 h2m h00
    set m := commonLowerSeq (p : ℝ) (q : ℝ) C n
    have hmn : m ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    dsimp only
    rw [second_moment_ratio_eq_sum_termT (Fin n) (Fin n) hp hq hmn hmn,
      sum_termT_five_way_split (Fin n) (Fin n) p q hm1 hc_half.1 hc_half.2]
    linarith [h00]

/-- Asymptotic upper bound `\limsup_{n \to \infty} \mathbb{E}[N^2] / (\mathbb{E}[N])^2 \le 1`
for `partialIsoCount` along `commonLowerSeq`. -/
theorem limsup_second_moment_ratio_partialIsoCount_le_one {p q : unitInterval}
    (hpq : ((p : ℝ), (q : ℝ)) ∈ admissibleRegion) {C : ℕ → ℝ}
    (hC_top : Tendsto C atTop atTop)
    (hC_div : Tendsto (fun n : ℕ ↦ C n / Real.log n) atTop (𝓝 0)) :
    Filter.limsup
      (fun n : ℕ ↦
        let m := commonLowerSeq (p : ℝ) (q : ℝ) C n
        (∫ z, (partialIsoCount (Fin n) (Fin n) m z : ℝ) ^ 2
            ∂(pairGraphMeasure (Fin n) (Fin n) p q)) /
          (∫ z, (partialIsoCount (Fin n) (Fin n) m z : ℝ)
            ∂(pairGraphMeasure (Fin n) (Fin n) p q)) ^ 2)
      atTop ≤ 1 :=
  (tendsto_second_moment_ratio_partialIsoCount_one hpq hC_top hC_div).limsup_eq.le

end SecondMomentRatio

end Papers.arxiv_2410_00214
