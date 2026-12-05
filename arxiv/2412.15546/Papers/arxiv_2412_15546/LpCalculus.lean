module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhao-Rong Lai, Xiaotian Wu, Liangda Fang, Ziliang Chen, and Cheng Li,
   "De-singularity Subgradient for the $q$-th-Powered $\ell_p$-Norm Weber Location Problem",
   arXiv:2412.15546 (v1), https://arxiv.org/abs/2412.15546.
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.ConjExponents

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# $\ell_p$ Norm, Element-Wise Signed Powers, and Strict Convexity

Core $\ell_p$-norm and convexity infrastructure on `EuclideanSpace ℝ (Fin d)` for the
$q$-th-powered $\ell_p$-norm Weber location problem (`arXiv:2412.15546v1`). This module defines
the coordinate $\ell_p$ norm `lpNorm` via `PiLp (ENNReal.ofReal p)`, the element-wise signed
power map `signedRpowVec`, and proves continuity, coercivity, convexity, and strict convexity of
$y \mapsto \|y\|_p^q$ for $1 < p, q$.

## Main declarations

- `Papers.arxiv_2412_15546.lpNorm`, `lpNorm_def`, `lpNorm_eq_sum`, `lpNorm_zero`, `lpNorm_one`,
  `lpNorm_two`, `lpNorm_nonneg`, `lpNorm_eq_zero`, `lpNorm_pos_iff`, `lpNorm_neg`, `lpNorm_smul`,
  `lpNorm_add_le`, `abs_apply_le_lpNorm`, `lpNorm_le_const_mul_norm`, `norm_le_const_mul_lpNorm`,
  `continuous_lpNorm`, `tendsto_lpNorm_cocompact`: $\ell_p$ norm on `EuclideanSpace ℝ (Fin d)` and
  its metric, norm-equivalence, continuity, and coercivity properties.
- `Papers.arxiv_2412_15546.signedRpow`, `signedRpow_def`, `signedRpow_zero`,
  `signedRpow_of_pos`, `signedRpow_of_neg`, `abs_signedRpow`, `mul_signedRpow`,
  `Papers.arxiv_2412_15546.signedRpowVec`, `signedRpowVec_def`, `signedRpowVec_apply`,
  `signedRpowVec_zero`, `lpNorm_signedRpowVec`, `inner_signedRpowVec`: element-wise signed real
  powers and their $\ell_p$/inner duality identities for Hölder conjugates.
- `Papers.arxiv_2412_15546.convexOn_lpNorm`,
  `Papers.arxiv_2412_15546.convexOn_lpNorm_rpow`,
  `Papers.arxiv_2412_15546.lpNorm_combo_lt_of_not_sameRay`,
  `Papers.arxiv_2412_15546.strictConvexOn_lpNorm_rpow`: convexity of $\|\cdot\|_p^q$
  ($1 \le p, q$) and strict convexity ($1 < p, q$).

## Source correspondence

- `arXiv:2412.15546v1` (`AAAI_qppnwaws.tex`):
  - Section 3: convexity and strict convexity of
    $y \mapsto \|y\|_p^q$.
  - Section 3.2 & Supplementary Section B.4:
    element-wise signed power `signedRpowVec` and equality in Hölder's inequality.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2412_15546

/-! ### The $\ell_p$ Norm on Euclidean Space -/

section LpNorm

/-- The $\ell_p$ norm on `EuclideanSpace ℝ (Fin d)`, defined via `PiLp (ENNReal.ofReal p)`. -/
noncomputable def lpNorm {d : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp y)‖

/-- Definitional unfolding of `lpNorm`. -/
theorem lpNorm_def {d : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    lpNorm p y = ‖WithLp.toLp (ENNReal.ofReal p) (WithLp.ofLp y)‖ := by
  rfl

/-- For `0 < p`, the $\ell_p$ norm equals $(\sum_t |y_t|^p)^{1/p}$. -/
theorem lpNorm_eq_sum {d : ℕ} {p : ℝ} (hp : 0 < p) (y : EuclideanSpace ℝ (Fin d)) :
    lpNorm p y = (∑ t : Fin d, |y t| ^ p) ^ (1 / p) := by
  have hto : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hpos : 0 < (ENNReal.ofReal p).toReal := by rw [hto]; exact hp
  rw [lpNorm_def, PiLp.norm_eq_sum (p := ENNReal.ofReal p) hpos]
  simp only [hto, Real.norm_eq_abs]

/-- The $\ell_p$ norm of `0` is `0` for every real `p`. -/
@[simp, grind =]
theorem lpNorm_zero {d : ℕ} (p : ℝ) : lpNorm p (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  rcases le_or_gt p 0 with hp | hp
  · rw [lpNorm_def, ENNReal.ofReal_of_nonpos hp, PiLp.norm_eq_card]
    simp
  · rw [lpNorm_eq_sum hp]
    simp [hp.ne']

/-- The $\ell_1$ norm equals the sum of absolute coordinates. -/
theorem lpNorm_one {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    lpNorm 1 y = ∑ t : Fin d, |y t| := by
  rw [lpNorm_eq_sum zero_lt_one]
  simp

/-- The $\ell_2$ norm coincides with the ambient Euclidean norm. -/
theorem lpNorm_two {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) : lpNorm 2 y = ‖y‖ := by
  rw [lpNorm_def, show ENNReal.ofReal 2 = 2 from by norm_num, WithLp.toLp_ofLp]

/-- The $\ell_p$ norm is nonnegative for every real `p`. -/
theorem lpNorm_nonneg {d : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ lpNorm p y := by
  rcases le_or_gt p 0 with hp | hp
  · rw [lpNorm_def, ENNReal.ofReal_of_nonpos hp, PiLp.norm_eq_card]
    exact Nat.cast_nonneg _
  · rw [lpNorm_eq_sum hp]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _

/-- For `0 < p`, the $\ell_p$ norm vanishes if and only if the vector is `0`. -/
theorem lpNorm_eq_zero {d : ℕ} {p : ℝ} (hp : 0 < p) {y : EuclideanSpace ℝ (Fin d)} :
    lpNorm p y = 0 ↔ y = 0 := by
  rw [lpNorm_eq_sum hp, Real.rpow_eq_zero (Finset.sum_nonneg fun _ _ ↦ by positivity)
    (one_div_ne_zero hp.ne'), Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by positivity)]
  constructor
  · intro h
    ext t
    have ht := h t (Finset.mem_univ t)
    rwa [Real.rpow_eq_zero (abs_nonneg _) hp.ne', abs_eq_zero] at ht
  · rintro rfl t _
    simp [hp.ne']

/-- For `0 < p`, the $\ell_p$ norm is strictly positive if and only if the vector is nonzero. -/
theorem lpNorm_pos_iff {d : ℕ} {p : ℝ} (hp : 0 < p) {y : EuclideanSpace ℝ (Fin d)} :
    0 < lpNorm p y ↔ y ≠ 0 :=
  (lpNorm_nonneg p y).lt_iff_ne'.trans (lpNorm_eq_zero hp).not

/-- Negating a vector preserves its $\ell_p$ norm for every real `p`. -/
theorem lpNorm_neg {d : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    lpNorm p (-y) = lpNorm p y := by
  rcases le_or_gt p 0 with hp | hp
  · rw [lpNorm_def, lpNorm_def, ENNReal.ofReal_of_nonpos hp, PiLp.norm_eq_card,
      PiLp.norm_eq_card]
    simp [PiLp.neg_apply]
  · simp only [lpNorm_eq_sum hp, PiLp.neg_apply, abs_neg]

/-- For `0 < p`, scaling a vector by `c` scales its $\ell_p$ norm by `|c|`. -/
theorem lpNorm_smul {d : ℕ} {p : ℝ} (hp : 0 < p) (c : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    lpNorm p (c • y) = |c| * lpNorm p y := by
  rw [lpNorm_eq_sum hp, lpNorm_eq_sum hp]
  simp_rw [PiLp.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
  rw [← Finset.mul_sum,
    Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Minkowski's triangle inequality for `lpNorm` when `1 ≤ p`. -/
theorem lpNorm_add_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (u v : EuclideanSpace ℝ (Fin d)) :
    lpNorm p (u + v) ≤ lpNorm p u + lpNorm p v := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rw [lpNorm_eq_sum hp0, lpNorm_eq_sum hp0, lpNorm_eq_sum hp0]
  simpa only [PiLp.add_apply] using Real.Lp_add_le Finset.univ (fun t ↦ u t) (fun t ↦ v t) hp

/-- For `0 < p`, every coordinate magnitude is bounded by the $\ell_p$ norm. -/
theorem abs_apply_le_lpNorm {d : ℕ} {p : ℝ} (hp : 0 < p) (y : EuclideanSpace ℝ (Fin d))
    (t : Fin d) : |y t| ≤ lpNorm p y := by
  rw [lpNorm_eq_sum hp]
  have hle : |y t| ^ p ≤ ∑ i : Fin d, |y i| ^ p :=
    Finset.single_le_sum (f := fun i ↦ |y i| ^ p) (fun _ _ ↦ by positivity) (Finset.mem_univ t)
  calc |y t| = (|y t| ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
    _ ≤ (∑ i : Fin d, |y i| ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (by positivity) hle (by positivity)

/-- For `0 < p`, `lpNorm p y` is bounded by `d ^ (1 / p) * ‖y‖`. -/
theorem lpNorm_le_const_mul_norm {d : ℕ} {p : ℝ} (hp : 0 < p) (y : EuclideanSpace ℝ (Fin d)) :
    lpNorm p y ≤ (d : ℝ) ^ (1 / p) * ‖y‖ := by
  rw [lpNorm_eq_sum hp]
  have hsum : ∑ t : Fin d, |y t| ^ p ≤ (d : ℝ) * ‖y‖ ^ p := by
    calc ∑ t : Fin d, |y t| ^ p ≤ ∑ _t : Fin d, ‖y‖ ^ p := by
          refine Finset.sum_le_sum fun t _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ hp.le
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y t
      _ = (d : ℝ) * ‖y‖ ^ p := by simp
  calc (∑ t : Fin d, |y t| ^ p) ^ (1 / p)
      ≤ ((d : ℝ) * ‖y‖ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum (by positivity)
    _ = (d : ℝ) ^ (1 / p) * ‖y‖ := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
          ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- For `0 < p`, the Euclidean norm `‖y‖` is bounded by `Real.sqrt d * lpNorm p y`. -/
theorem norm_le_const_mul_lpNorm {d : ℕ} {p : ℝ} (hp : 0 < p) (y : EuclideanSpace ℝ (Fin d)) :
    ‖y‖ ≤ Real.sqrt d * lpNorm p y := by
  have hsq : ‖y‖ ^ 2 ≤ (d : ℝ) * lpNorm p y ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ t : Fin d, (y t) ^ 2 = ∑ t : Fin d, |y t| ^ 2 := by simp_rw [sq_abs]
      _ ≤ ∑ _t : Fin d, lpNorm p y ^ 2 := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have hle := abs_apply_le_lpNorm hp y t
          nlinarith [abs_nonneg (y t)]
      _ = (d : ℝ) * lpNorm p y ^ 2 := by simp
  calc ‖y‖ = Real.sqrt (‖y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg y)).symm
    _ ≤ Real.sqrt ((d : ℝ) * lpNorm p y ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt d * lpNorm p y := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (lpNorm_nonneg p y)]

/-- For `0 < p`, `lpNorm p` is continuous on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_lpNorm {d : ℕ} {p : ℝ} (hp : 0 < p) : Continuous (lpNorm (d := d) p) := by
  have hfn : lpNorm (d := d) p = fun y ↦ (∑ t : Fin d, |y t| ^ p) ^ (1 / p) :=
    funext (lpNorm_eq_sum hp)
  rw [hfn]
  refine Continuous.rpow_const ?_ fun _ ↦ Or.inr (by positivity)
  refine continuous_finsetSum Finset.univ fun t _ ↦ ?_
  exact ((PiLp.continuous_apply 2 _ t).abs).rpow_const fun _ ↦ Or.inr hp.le

/-- For `1 ≤ p`, `lpNorm p` tends to `+∞` along the `cocompact` filter. -/
theorem tendsto_lpNorm_cocompact {d : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (lpNorm (d := d) p) (cocompact (EuclideanSpace ℝ (Fin d))) atTop := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [cocompact_eq_bot]
    exact tendsto_bot
  · have hp0 : 0 < p := zero_lt_one.trans_le hp
    have hpos : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hd))
    have hmul : Tendsto (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt d * lpNorm p y)
        (cocompact (EuclideanSpace ℝ (Fin d))) atTop :=
      tendsto_atTop_mono (norm_le_const_mul_lpNorm hp0) tendsto_norm_cocompact_atTop
    exact (tendsto_const_mul_atTop_of_pos hpos).1 hmul

end LpNorm

/-! ### Element-Wise Signed Real Powers and Hölder Equality -/

section SignedRpow

/-- Signed real power `sign u * |u| ^ α`. -/
noncomputable def signedRpow (α u : ℝ) : ℝ :=
  SignType.sign u * |u| ^ α

/-- Definitional unfolding of `signedRpow`. -/
theorem signedRpow_def (α u : ℝ) : signedRpow α u = SignType.sign u * |u| ^ α := by
  rfl

/-- The signed power of `0` is `0` for every real exponent. -/
@[simp, grind =]
theorem signedRpow_zero (α : ℝ) : signedRpow α 0 = 0 := by
  simp [signedRpow_def]

/-- For `0 < u`, `signedRpow α u` reduces to `u ^ α`. -/
theorem signedRpow_of_pos {α u : ℝ} (hu : 0 < u) : signedRpow α u = u ^ α := by
  rw [signedRpow_def, sign_pos hu, SignType.coe_one, one_mul, abs_of_pos hu]

/-- For `u < 0`, `signedRpow α u` reduces to `-((-u) ^ α)`. -/
theorem signedRpow_of_neg {α u : ℝ} (hu : u < 0) : signedRpow α u = -((-u) ^ α) := by
  rw [signedRpow_def, sign_neg hu, SignType.coe_neg_one, neg_one_mul, abs_of_neg hu]

/-- The absolute value of `signedRpow α u` is `|u| ^ α` whenever `0 < α` or `u ≠ 0`. -/
theorem abs_signedRpow {α u : ℝ} (h : 0 < α ∨ u ≠ 0) : |signedRpow α u| = |u| ^ α := by
  rcases eq_or_ne u 0 with rfl | hu
  · have hα : 0 < α := h.resolve_right (not_not.2 rfl)
    simp [Real.zero_rpow hα.ne']
  · rw [signedRpow_def, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg u) _)]
    rcases hu.lt_or_gt with hlt | hgt
    · rw [sign_neg hlt, SignType.coe_neg_one, abs_neg, abs_one, one_mul]
    · rw [sign_pos hgt, SignType.coe_one, abs_one, one_mul]

/-- Multiplying `u` by `signedRpow α u` yields `|u| ^ (α + 1)` when `0 < α + 1` or `u ≠ 0`. -/
theorem mul_signedRpow {α u : ℝ} (h : 0 < α + 1 ∨ u ≠ 0) :
    u * signedRpow α u = |u| ^ (α + 1) := by
  rcases eq_or_ne u 0 with rfl | hu
  · have hα : 0 < α + 1 := h.resolve_right (not_not.2 rfl)
    simp [Real.zero_rpow hα.ne']
  · calc u * signedRpow α u = (u * (SignType.sign u : ℝ)) * |u| ^ α := by
          rw [signedRpow_def, mul_assoc]
      _ = |u| ^ (1 : ℝ) * |u| ^ α := by rw [self_mul_sign, Real.rpow_one]
      _ = |u| ^ (1 + α) := (Real.rpow_add (abs_pos.2 hu) 1 α).symm
      _ = |u| ^ (α + 1) := by ring_nf

/-- Element-wise signed real power of a vector in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def signedRpowVec {d : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun t ↦ signedRpow α (v t)

/-- Definitional unfolding of `signedRpowVec`. -/
theorem signedRpowVec_def {d : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    signedRpowVec α v = WithLp.toLp 2 fun t ↦ signedRpow α (v t) := by
  rfl

/-- Coordinate evaluation of `signedRpowVec`. -/
@[simp, grind =]
theorem signedRpowVec_apply {d : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin d)) (t : Fin d) :
    signedRpowVec α v t = signedRpow α (v t) := by
  rfl

/-- The element-wise signed power of `0` is `0`. -/
@[simp, grind =]
theorem signedRpowVec_zero {d : ℕ} (α : ℝ) :
    signedRpowVec α (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext t
  simp

/-- For Hölder conjugates `p` and `r`, the $\ell_p$ norm of `signedRpowVec (r / p) v` is
`lpNorm r v ^ (r / p)`. -/
theorem lpNorm_signedRpowVec {d : ℕ} {p r : ℝ} (hp : p.HolderConjugate r)
    (v : EuclideanSpace ℝ (Fin d)) :
    lpNorm p (signedRpowVec (r / p) v) = lpNorm r v ^ (r / p) := by
  have hrp : 0 < r / p := div_pos hp.symm.pos hp.pos
  have hexp : 1 / p = 1 / r * (r / p) := by field_simp [hp.ne_zero, hp.symm.ne_zero]
  rw [lpNorm_eq_sum hp.pos, lpNorm_eq_sum hp.symm.pos,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity), ← hexp]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [signedRpowVec_apply, abs_signedRpow (Or.inl hrp), ← Real.rpow_mul (abs_nonneg _),
    div_mul_cancel₀ _ hp.ne_zero]

/-- For Hölder conjugates `p` and `r`, `⟪v, signedRpowVec (r / p) v⟫_ℝ = lpNorm r v ^ r`. -/
theorem inner_signedRpowVec {d : ℕ} {p r : ℝ} (hp : p.HolderConjugate r)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, signedRpowVec (r / p) v⟫_ℝ = lpNorm r v ^ r := by
  have hrp : r / p + 1 = r := by
    rw [hp.symm.div_conj_eq_sub_one, sub_add_cancel]
  rw [PiLp.inner_apply, lpNorm_eq_sum hp.symm.pos,
    ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
    one_div_mul_cancel hp.symm.ne_zero, Real.rpow_one]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, signedRpowVec_apply]
  rw [mul_comm (signedRpow _ _), mul_signedRpow (Or.inl (hrp.symm ▸ hp.symm.pos)), hrp]

end SignedRpow

/-! ### Convexity and Strict Convexity of $\ell_p$ Powers -/

section Convexity

/-- For `1 ≤ p`, `lpNorm p` is convex on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_lpNorm {d : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm (d := d) p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine (lpNorm_add_le hp (a • x) (b • y)).trans_eq ?_
  simp only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]

/-- For `1 ≤ p` and `1 ≤ q`, `y ↦ lpNorm p y ^ q` is convex on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_lpNorm_rpow {d : ℕ} {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin d) ↦ lpNorm p y ^ q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hle := (convexOn_lpNorm hp).2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hle ⊢
  calc lpNorm p (a • x + b • y) ^ q ≤ (a * lpNorm p x + b * lpNorm p y) ^ q :=
        Real.rpow_le_rpow (lpNorm_nonneg _ _) hle (zero_le_one.trans hq)
    _ ≤ a * lpNorm p x ^ q + b * lpNorm p y ^ q := by
        simpa only [smul_eq_mul] using
          (convexOn_rpow hq).2 (mem_Ici.2 (lpNorm_nonneg p x)) (mem_Ici.2 (lpNorm_nonneg p y))
            ha hb hab

private theorem strictConvexSpace_piLp {d : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) :
    StrictConvexSpace ℝ (PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) := by
  refine StrictConvexSpace.of_norm_add_ne_two fun f g hf hg hfg h2 ↦ hfg ?_
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hto : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hpos : 0 < (ENNReal.ofReal p).toReal := by rw [hto]; exact hp0
  have hsp (u : PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) :
      ∑ i : Fin d, ‖u i‖ ^ p = ‖u‖ ^ p := by
    rw [PiLp.norm_eq_sum (p := ENNReal.ofReal p) hpos, hto, one_div,
      Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hp0.ne']
  have hmid : ‖(2⁻¹ : ℝ) • (f + g)‖ = 1 := by
    rw [norm_smul, h2, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hconv := TauCeti.strictConvexOn_norm_rpow (E := ℝ) hp
  have hle_pt (i : Fin d) :
      ‖((2⁻¹ : ℝ) • (f + g)) i‖ ^ p ≤ 2⁻¹ * ‖f i‖ ^ p + 2⁻¹ * ‖g i‖ ^ p := by
    simpa only [PiLp.smul_apply, PiLp.add_apply, smul_add, smul_eq_mul] using
      hconv.convexOn.2 (mem_univ (f i)) (mem_univ (g i)) (by norm_num) (by norm_num) (by norm_num)
  have heq_pt := (Finset.sum_eq_sum_iff_of_le fun i _ ↦ hle_pt i).1 <| by
    rw [hsp, hmid, Real.one_rpow, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsp, hsp, hf, hg, Real.one_rpow]
    norm_num
  ext i
  by_contra hne
  have hlt := hconv.2 (mem_univ (f i)) (mem_univ (g i)) hne (by norm_num : (0 : ℝ) < 2⁻¹)
    (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  have hpt := heq_pt i (Finset.mem_univ i)
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_add, smul_eq_mul] at hpt hlt
  linarith

/-- For `1 < p`, any nontrivial positive convex combination of vectors not lying on a common ray
strictly reduces the $\ell_p$ norm relative to the convex combination of norms. -/
theorem lpNorm_combo_lt_of_not_sameRay {d : ℕ} {p : ℝ} (hp : 1 < p) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1) {u v : EuclideanSpace ℝ (Fin d)} (hray : ¬ SameRay ℝ u v) :
    lpNorm p (a • u + b • v) < a * lpNorm p u + b * lpNorm p v := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hfact : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  have hsc : StrictConvexSpace ℝ (PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ)) :=
    strictConvexSpace_piLp hp
  let e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ]
      PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).trans
      (WithLp.linearEquiv (ENNReal.ofReal p) ℝ (Fin d → ℝ)).symm
  have hray' : ¬ SameRay ℝ (e (a • u)) (e (b • v)) := by
    rw [SameRay.sameRay_map_iff]
    intro h
    have h1 := (h.pos_smul_left (inv_pos.2 ha)).pos_smul_right (inv_pos.2 hb)
    simp only [smul_smul, inv_mul_cancel₀ ha.ne', inv_mul_cancel₀ hb.ne', one_smul] at h1
    exact hray h1
  by_cases hnorm : lpNorm p u = lpNorm p v
  · have hne_vec : e u ≠ e v := fun heq ↦ hray <| by
      rw [e.injective heq]
    have hmem := @combo_mem_ball_of_ne _ _ _ hsc (e u) (e v) 0 a b (lpNorm p u)
      (by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq rfl)
      (by rw [Metric.mem_closedBall, dist_zero_right]; exact hnorm.symm.le)
      hne_vec ha hb hab
    rw [Metric.mem_ball, dist_zero_right, ← map_smul, ← map_smul, ← map_add] at hmem
    change lpNorm p (a • u + b • v) < lpNorm p u at hmem
    calc lpNorm p (a • u + b • v) < lpNorm p u := hmem
      _ = (a + b) * lpNorm p u := by rw [hab, one_mul]
      _ = a * lpNorm p u + b * lpNorm p v := by rw [add_mul, hnorm]
  · have hlt := @norm_add_lt_of_not_sameRay _ _ _ hsc (e (a • u)) (e (b • v)) hray'
    have he (x : EuclideanSpace ℝ (Fin d)) : ‖e x‖ = lpNorm p x := rfl
    rw [← map_add, he, he, he, lpNorm_smul hp0, lpNorm_smul hp0,
      abs_of_pos ha, abs_of_pos hb] at hlt
    exact hlt

/-- For `1 < p` and `1 < q`, `y ↦ lpNorm p y ^ q` is strictly convex on
`EuclideanSpace ℝ (Fin d)`. -/
theorem strictConvexOn_lpNorm_rpow {d : ℕ} {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    StrictConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin d) ↦ lpNorm p y ^ q) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  simp only [smul_eq_mul]
  by_cases hray : SameRay ℝ u v
  · have hfact : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
    let e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ]
        PiLp (ENNReal.ofReal p) (fun _ : Fin d ↦ ℝ) :=
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).trans
        (WithLp.linearEquiv (ENNReal.ofReal p) ℝ (Fin d → ℝ)).symm
    have hne : lpNorm p u ≠ lpNorm p v := fun heq ↦ huv <| e.injective <|
      ((SameRay.sameRay_map_iff e).2 hray).eq_of_norm_eq heq
    have hle := (convexOn_lpNorm hp.le).2 (mem_univ u) (mem_univ v) ha.le hb.le hab
    simp only [smul_eq_mul] at hle
    calc lpNorm p (a • u + b • v) ^ q ≤ (a * lpNorm p u + b * lpNorm p v) ^ q :=
          Real.rpow_le_rpow (lpNorm_nonneg _ _) hle hq0.le
      _ < a * lpNorm p u ^ q + b * lpNorm p v ^ q := by
          simpa only [smul_eq_mul] using (strictConvexOn_rpow hq).2
            (mem_Ici.2 (lpNorm_nonneg p u)) (mem_Ici.2 (lpNorm_nonneg p v)) hne ha hb hab
  · have hlt := lpNorm_combo_lt_of_not_sameRay hp ha hb hab hray
    calc lpNorm p (a • u + b • v) ^ q < (a * lpNorm p u + b * lpNorm p v) ^ q :=
          Real.rpow_lt_rpow (lpNorm_nonneg _ _) hlt hq0
      _ ≤ a * lpNorm p u ^ q + b * lpNorm p v ^ q := by
          simpa only [smul_eq_mul] using (convexOn_rpow hq.le).2
            (mem_Ici.2 (lpNorm_nonneg p u)) (mem_Ici.2 (lpNorm_nonneg p v)) ha.le hb.le hab

end Convexity

end Papers.arxiv_2412_15546
