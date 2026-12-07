module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhao-Rong Lai, Xiaotian Wu, Liangda Fang, Ziliang Chen, and Cheng Li,
   "De-singularity Subgradient for the $q$-th-Powered $\ell_p$-Norm Weber Location Problem",
   arXiv:2412.15546 (v2), https://arxiv.org/abs/2412.15546.
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2412_15546.LpCalculus
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# $\ell_p$ Gradients, Hölder Duality, Subdifferentials, and Reverse Young Inequalities

Analytic derivatives, Hölder duality, exact subdifferentials of $z \mapsto \|z - a\|_p$, and
reverse-exponent Young inequalities for `arXiv:2412.15546v2` on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `Papers.arxiv_2412_15546.hasDerivAt_abs_sub_rpow`,
  `Papers.arxiv_2412_15546.hasGradientAt_lpNorm_rpow_of_ne`,
  `Papers.arxiv_2412_15546.hasGradientAt_lpNorm_rpow_self_of_one_lt`: derivatives and gradients
  of $z \mapsto \|z - a\|_p^q$ away from coordinate singularities and at $a$ for $q > 1$.
- `Papers.arxiv_2412_15546.abs_inner_le_lpNorm_mul_lpNorm`,
  `Papers.arxiv_2412_15546.inner_le_lpNorm_mul_lpNorm`,
  `Papers.arxiv_2412_15546.subdifferential_lpNorm_sub_self`,
  `Papers.arxiv_2412_15546.subdifferential_lpNorm_one_sub`: Hölder's inequality and exact
  subdifferentials of $\|\cdot - a\|_p$ for $p > 1$ and $p = 1$.
- `Papers.arxiv_2412_15546.rpow_mul_rpow_ge_add_div_nonneg`,
  `Papers.arxiv_2412_15546.rpow_mul_rpow_ge_add_div`: reverse-exponent Young inequalities.

## Source correspondence

- `arXiv:2412.15546v2` (`AAAI_qppnwaws.tex`):
  - Section 3.2 & Supplementary Section B.3:
    gradients and subdifferentials of $\|\cdot - a\|_p$, Hölder duality.
  - Supplementary Section B.1: `rpow_mul_rpow_ge_add_div`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2412_15546

/-! ### Derivatives, Hölder Inequality, and Subdifferentials -/

section CalculusAndSubdiff

/-- Derivative of `u ↦ |u - c| ^ p` at any `x : ℝ` when `1 < p`. -/
theorem hasDerivAt_abs_sub_rpow (c x : ℝ) {p : ℝ} (hp : 1 < p) :
    HasDerivAt (fun u : ℝ ↦ |u - c| ^ p) (p * |x - c| ^ (p - 2) * (x - c)) x := by
  rcases eq_or_ne x c with rfl | hne
  · have hp1 : 0 < p - 1 := sub_pos.2 hp
    have hzero : p * |x - x| ^ (p - 2) * (x - x) = 0 := by simp
    rw [hzero, hasDerivAt_iff_tendsto]
    have hfn : (fun x' : ℝ ↦ ‖x' - x‖⁻¹ * ‖|x' - x| ^ p - |x - x| ^ p - (x' - x) • (0 : ℝ)‖) =
        fun x' : ℝ ↦ |x' - x| ^ (p - 1) := by
      ext u
      simp only [sub_self, abs_zero, Real.zero_rpow (zero_lt_one.trans hp).ne', sub_zero,
        smul_zero, Real.norm_eq_abs, abs_abs, Real.abs_rpow_of_nonneg (abs_nonneg _)]
      rcases eq_or_ne u x with rfl | hu
      · simp [hp1.ne']
      · have hpos : 0 < |u - x| := abs_pos.2 (sub_ne_zero.2 hu)
        rw [← Real.rpow_neg_one, ← Real.rpow_add hpos, neg_add_eq_sub]
    rw [hfn]
    have hcont : Continuous fun u : ℝ ↦ |u - x| ^ (p - 1) :=
      ((continuous_id.sub continuous_const).abs).rpow_const fun _ ↦ Or.inr hp1.le
    simpa [hp1.ne'] using (hcont.continuousAt (x := x)).tendsto
  · have hsub : x - c ≠ 0 := sub_ne_zero.2 hne
    have habs : HasDerivAt (fun u : ℝ ↦ |u - c|) (SignType.sign (x - c) : ℝ) x := by
      convert (hasDerivAt_abs hsub).comp x ((hasDerivAt_id x).sub_const c) using 1
      · ext u; simp [sub_eq_neg_add]
      · ring
    have hrpow : HasDerivAt (fun u : ℝ ↦ |u - c| ^ p)
        ((SignType.sign (x - c) : ℝ) * p * |x - c| ^ (p - 1)) x :=
      habs.rpow_const (Or.inl (abs_ne_zero.2 hsub))
    refine hrpow.congr_deriv ?_
    have hpos : 0 < |x - c| := abs_pos.2 hsub
    calc (SignType.sign (x - c) : ℝ) * p * |x - c| ^ (p - 1)
        = p * (|x - c| ^ (p - 2) * |x - c| ^ (1 : ℝ)) * (SignType.sign (x - c) : ℝ) := by
          rw [← Real.rpow_add hpos]
          ring_nf
      _ = p * |x - c| ^ (p - 2) * (|x - c| * (SignType.sign (x - c) : ℝ)) := by
          rw [Real.rpow_one]
          ring
      _ = p * |x - c| ^ (p - 2) * (x - c) := by rw [abs_mul_sign]

/-- Gradient of `z ↦ lpNorm p (z - a) ^ q` at `y` when `1 ≤ p`, `1 ≤ q`, and either `1 < p ∧ y ≠ a`
or `p = 1 ∧ ∀ t, y t ≠ a t`. -/
theorem hasGradientAt_lpNorm_rpow_of_ne {d : ℕ} {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {y a : EuclideanSpace ℝ (Fin d)} (hne : (1 < p ∧ y ≠ a) ∨ (p = 1 ∧ ∀ t, y t ≠ a t)) :
    HasGradientAt (fun z ↦ lpNorm p (z - a) ^ q)
      (WithLp.toLp 2 fun t ↦
        if y t = a t then 0
        else q * lpNorm p (y - a) ^ (q - p) * |y t - a t| ^ (p - 2) * (y t - a t)) y := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfn : (fun z : EuclideanSpace ℝ (Fin d) ↦ lpNorm p (z - a) ^ q) =
      fun z ↦ (∑ t : Fin d, |z t - a t| ^ p) ^ (q / p) := by
    ext z
    rw [lpNorm_eq_sum hp0, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
      one_div_mul_eq_div]
    rfl
  rw [hfn]
  let c : Fin d → ℝ := fun t ↦
    if y t = a t then 0 else p * |y t - a t| ^ (p - 2) * (y t - a t)
  have hcoord : ∀ t : Fin d,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ |z t - a t| ^ p)
        (c t • EuclideanSpace.proj (𝕜 := ℝ) t) y := by
    intro t
    have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z t)
        (EuclideanSpace.proj (𝕜 := ℝ) t) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) t).hasFDerivAt
    rcases hne with ⟨hp1, _⟩ | ⟨rfl, hcoord_ne⟩
    · have hd := (hasDerivAt_abs_sub_rpow (a t) (y t) hp1).comp_hasFDerivAt y hproj
      refine hd.congr_fderiv ?_
      simp only [c]
      split_ifs with ht
      · simp [ht]
      · rfl
    · have hsub : y t - a t ≠ 0 := sub_ne_zero.2 (hcoord_ne t)
      have habs : HasDerivAt (fun u : ℝ ↦ |u - a t| ^ (1 : ℝ))
          (SignType.sign (y t - a t) : ℝ) (y t) := by
        convert (hasDerivAt_abs hsub).comp (y t)
          ((hasDerivAt_id (y t)).sub_const (a t)) using 1
        · ext u; simp
        · ring
      have hd := habs.comp_hasFDerivAt y hproj
      refine hd.congr_fderiv ?_
      simp only [c, hcoord_ne t, ↓reduceIte]
      congr 1
      rw [one_mul, show (1 - 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      rcases hsub.lt_or_gt with hlt | hgt
      · rw [sign_neg hlt, SignType.coe_neg_one, abs_of_neg hlt]
        field_simp [hsub]
      · rw [sign_pos hgt, SignType.coe_one, abs_of_pos hgt]
        field_simp [hsub]
  have hg : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ∑ t : Fin d, |z t - a t| ^ p)
      (∑ t : Fin d, c t • EuclideanSpace.proj (𝕜 := ℝ) t) y := by
    convert HasFDerivAt.sum (u := Finset.univ) fun t _ ↦ hcoord t using 1
    ext z
    simp only [Finset.sum_apply]
  have hnz : (∑ t : Fin d, |y t - a t| ^ p) ≠ 0 ∨ 1 ≤ q / p := by
    rcases hne with ⟨_, hya⟩ | ⟨rfl, _⟩
    · left
      have hpos : 0 < lpNorm p (y - a) := (lpNorm_pos_iff hp0).2 (sub_ne_zero.2 hya)
      have hpow : lpNorm p (y - a) ^ p = ∑ t : Fin d, |y t - a t| ^ p := by
        rw [lpNorm_eq_sum hp0, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
          one_div_mul_cancel hp0.ne', Real.rpow_one]
        rfl
      rw [← hpow]
      exact (Real.rpow_pos_of_pos hpos p).ne'
    · right
      simpa using hq
  have hfull := hg.rpow_const hnz
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hfull.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    EuclideanSpace.coe_proj, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hsum_eq : ∑ s : Fin d, |y s - a s| ^ p = lpNorm p (y - a) ^ p := by
    rw [lpNorm_eq_sum hp0, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
      one_div_mul_cancel hp0.ne', Real.rpow_one]
    rfl
  rw [hsum_eq, ← Real.rpow_mul (lpNorm_nonneg _ _),
    show p * (q / p - 1) = q - p by field_simp [hp0.ne']]
  simp only [c]
  split_ifs with ht
  · simp
  · ring_nf
    simp [hp0.ne']

/-- For `1 ≤ p` and `1 < q`, the gradient of `z ↦ lpNorm p (z - a) ^ q` at `a` is `0`. -/
theorem hasGradientAt_lpNorm_rpow_self_of_one_lt {d : ℕ} {p q : ℝ} (hp : 1 ≤ p) (hq : 1 < q)
    (a : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun z ↦ lpNorm p (z - a) ^ q) 0 a := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.2 hq
  rw [hasGradientAt_iff_tendsto]
  have hle : ∀ z : EuclideanSpace ℝ (Fin d),
      ‖z - a‖⁻¹ * ‖lpNorm p (z - a) ^ q - lpNorm p (a - a) ^ q -
          ⟪(0 : EuclideanSpace ℝ (Fin d)), z - a⟫_ℝ‖ ≤
        ((d : ℝ) ^ (1 / p)) ^ q * ‖z - a‖ ^ (q - 1) := by
    intro z
    simp only [sub_self, lpNorm_zero, Real.zero_rpow hq0.ne', sub_zero, inner_zero_left,
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (lpNorm_nonneg p (z - a)) q)]
    rcases eq_or_ne z a with rfl | hne
    · simp [hq1.ne']
    · have hnorm : 0 < ‖z - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      calc ‖z - a‖⁻¹ * lpNorm p (z - a) ^ q
          ≤ ‖z - a‖⁻¹ * ((d : ℝ) ^ (1 / p) * ‖z - a‖) ^ q := by
            have hnn : 0 ≤ lpNorm p (z - a) := lpNorm_nonneg p (z - a)
            gcongr
            exact lpNorm_le_const_mul_norm hp0 (z - a)
        _ = ((d : ℝ) ^ (1 / p)) ^ q * (‖z - a‖ ^ (-1 : ℝ) * ‖z - a‖ ^ q) := by
            rw [Real.mul_rpow (by positivity) (norm_nonneg _), Real.rpow_neg_one]
            ring
        _ = ((d : ℝ) ^ (1 / p)) ^ q * ‖z - a‖ ^ (q - 1) := by
            rw [← Real.rpow_add hnorm, neg_add_eq_sub]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun z ↦ by positivity) hle
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦
      ((d : ℝ) ^ (1 / p)) ^ q * ‖z - a‖ ^ (q - 1) :=
    continuous_const.mul
      ((continuous_id.sub continuous_const).norm.rpow_const fun _ ↦ Or.inr hq1.le)
  simpa [hq1.ne'] using (hcont.continuousAt (x := a)).tendsto

/-- Hölder's inequality for the Euclidean inner product in absolute value. -/
theorem abs_inner_le_lpNorm_mul_lpNorm {d : ℕ} {p r : ℝ} (hp : p.HolderConjugate r)
    (u v : EuclideanSpace ℝ (Fin d)) :
    |⟪u, v⟫_ℝ| ≤ lpNorm p u * lpNorm r v := by
  rw [PiLp.inner_apply, lpNorm_eq_sum hp.pos, lpNorm_eq_sum hp.symm.pos]
  simp only [RCLike.inner_apply, conj_trivial]
  calc |∑ t : Fin d, v t * u t| ≤ ∑ t : Fin d, |v t * u t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t : Fin d, |u t| * |v t| := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [abs_mul, mul_comm]
    _ ≤ (∑ t : Fin d, |u t| ^ p) ^ (1 / p) * (∑ t : Fin d, |v t| ^ r) ^ (1 / r) := by
        simpa using Real.inner_le_Lp_mul_Lq Finset.univ (fun t ↦ |u t|) (fun t ↦ |v t|) hp

/-- Hölder's inequality for the Euclidean inner product. -/
theorem inner_le_lpNorm_mul_lpNorm {d : ℕ} {p r : ℝ} (hp : p.HolderConjugate r)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫_ℝ ≤ lpNorm p u * lpNorm r v :=
  (le_abs_self _).trans (abs_inner_le_lpNorm_mul_lpNorm hp u v)

/-- Subdifferential of `z ↦ lpNorm p (z - a)` at `a` for Hölder conjugates `p, r` (`1 < p`). -/
theorem subdifferential_lpNorm_sub_self {d : ℕ} {p r : ℝ} (hp : p.HolderConjugate r)
    (a : EuclideanSpace ℝ (Fin d)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (lpNorm p (z - a) : EReal)) a = {b | lpNorm r b ≤ 1} := by
  ext b
  simp only [Set.mem_ofPred_eq, TauCeti.mem_subdifferential_coe_iff, sub_self, lpNorm_zero,
    zero_add, innerₗ_apply_apply]
  constructor
  · intro h
    have hw := h (a + signedRpowVec (r / p) b)
    rw [add_sub_cancel_left, real_inner_comm, inner_signedRpowVec hp b,
      lpNorm_signedRpowVec hp b] at hw
    by_contra! hgt
    have hexp : r / p < r := by
      rw [hp.symm.div_conj_eq_sub_one]
      linarith
    exact not_lt_of_ge hw (Real.rpow_lt_rpow_of_exponent_lt hgt hexp)
  · intro hb z
    calc ⟪z - a, b⟫_ℝ ≤ lpNorm p (z - a) * lpNorm r b := inner_le_lpNorm_mul_lpNorm hp (z - a) b
      _ ≤ lpNorm p (z - a) * 1 := mul_le_mul_of_nonneg_left hb (lpNorm_nonneg p (z - a))
      _ = lpNorm p (z - a) := mul_one _

/-- Subdifferential of `z ↦ lpNorm 1 (z - a)` at any `y`. -/
theorem subdifferential_lpNorm_one_sub {d : ℕ} (a y : EuclideanSpace ℝ (Fin d)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
      (fun z ↦ (lpNorm 1 (z - a) : EReal)) y =
      {b | ∀ t, (y t ≠ a t → b t = (SignType.sign (y t - a t) : ℝ)) ∧
        (y t = a t → |b t| ≤ 1)} := by
  ext b
  simp only [Set.mem_ofPred_eq, TauCeti.mem_subdifferential_coe_iff, innerₗ_apply_apply,
    lpNorm_one, PiLp.sub_apply]
  constructor
  · intro h t
    have hcoord (c : ℝ) : |y t - a t| + c * b t ≤ |y t - a t + c| := by
      have hz := h (y + c • EuclideanSpace.single t (1 : ℝ))
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        mul_ite, mul_one, mul_zero, add_sub_cancel_left] at hz
      rw [PiLp.inner_apply] at hz
      simp only [RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hz
      have hsplit : ∑ s : Fin d, |y s + (if s = t then c else 0) - a s| =
          |y t - a t + c| + ∑ s ∈ Finset.univ.erase t, |y s - a s| := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t)]
        simp only [↓reduceIte]
        congr 1
        · ring_nf
        · refine Finset.sum_congr rfl fun s hs ↦ ?_
          simp only [Finset.ne_of_mem_erase hs, ↓reduceIte, add_zero]
      have hsplitL : ∑ s : Fin d, |y s - a s| =
          |y t - a t| + ∑ s ∈ Finset.univ.erase t, |y s - a s| :=
        (Finset.add_sum_erase Finset.univ (fun s ↦ |y s - a s|) (Finset.mem_univ t)).symm
      linarith
    constructor
    · intro hne
      have hsub : y t - a t ≠ 0 := sub_ne_zero.2 hne
      have h1 := hcoord (-(y t - a t))
      have h2 := hcoord (y t - a t)
      simp only [add_neg_cancel, abs_zero, neg_mul] at h1
      have htwo : |y t - a t + (y t - a t)| = 2 * |y t - a t| := by
        rw [← two_mul, abs_mul, abs_of_pos two_pos]
      rw [htwo] at h2
      have heq : (y t - a t) * b t = |y t - a t| := by linarith
      rw [← self_mul_sign (y t - a t)] at heq
      exact mul_left_cancel₀ hsub heq
    · intro heq
      have h1 := hcoord 1
      have h2 := hcoord (-1)
      simp only [heq, sub_self, abs_zero, zero_add, one_mul, neg_mul, abs_one, abs_neg] at h1 h2
      exact abs_le.2 ⟨by linarith, h1⟩
  · intro hb z
    calc ∑ t : Fin d, |y t - a t| + ⟪z - y, b⟫_ℝ
        = ∑ t : Fin d, (|y t - a t| + (z t - y t) * b t) := by
          rw [PiLp.inner_apply, ← Finset.sum_add_distrib]
          congr 1
          ext t
          simp [RCLike.inner_apply, mul_comm]
      _ ≤ ∑ t : Fin d, |z t - a t| := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          rcases eq_or_ne (y t) (a t) with heq | hne
          · have hbt : |b t| ≤ 1 := (hb t).2 heq
            calc |y t - a t| + (z t - y t) * b t
                = (z t - a t) * b t := by simp [heq]
              _ ≤ |(z t - a t) * b t| := le_abs_self _
              _ = |z t - a t| * |b t| := abs_mul _ _
              _ ≤ |z t - a t| * 1 := mul_le_mul_of_nonneg_left hbt (abs_nonneg _)
              _ = |z t - a t| := mul_one _
          · have hbt : b t = (SignType.sign (y t - a t) : ℝ) := (hb t).1 hne
            have h1 : |b t| = 1 := by
              rw [hbt]
              rcases (sub_ne_zero.2 hne).lt_or_gt with hlt | hgt
              · simp [sign_neg hlt]
              · simp [sign_pos hgt]
            calc |y t - a t| + (z t - y t) * b t
                = b t * (y t - a t) + b t * (z t - y t) := by
                  rw [hbt, mul_comm (z t - y t), sign_mul_self]
              _ = b t * (z t - a t) := by ring
              _ ≤ |b t * (z t - a t)| := le_abs_self _
              _ = |z t - a t| := by rw [abs_mul, h1, one_mul]

end CalculusAndSubdiff

/-! ### Reverse-Exponent Young Inequalities -/

section ReverseYoung

/-- Reverse-exponent Young inequality for `u < 0`, `0 < v < 1`, `1 / u + 1 / v = 1`, `0 < a`, and
`0 ≤ b`. -/
theorem rpow_mul_rpow_ge_add_div_nonneg {u v a b : ℝ} (hu : u < 0) (hv0 : 0 < v) (hv1 : v < 1)
    (huv : 1 / u + 1 / v = 1) (ha : 0 < a) (hb : 0 ≤ b) :
    a / u + b / v ≤ a ^ (1 / u) * b ^ (1 / v) := by
  have hsum : v + (-v) / u = 1 := by
    have huv' : v + u = u * v := by
      field_simp [hu.ne, hv0.ne'] at huv
      linarith
    field_simp [hu.ne]
    linarith
  have hw2 : 0 ≤ (-v) / u := by linarith [hv1]
  have hgm := Real.geom_mean_le_arith_mean2_weighted hv0.le hw2
    (by positivity : 0 ≤ a ^ (1 / u) * b ^ (1 / v)) ha.le hsum
  have hlhs : (a ^ (1 / u) * b ^ (1 / v)) ^ v * a ^ ((-v) / u) = b := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul ha.le, ← Real.rpow_mul hb,
      one_div_mul_cancel hv0.ne', Real.rpow_one,
      mul_right_comm, ← Real.rpow_add ha,
      show 1 / u * v + (-v) / u = 0 by ring, Real.rpow_zero, one_mul]
  rw [hlhs] at hgm
  have hdiv : b / v ≤ a ^ (1 / u) * b ^ (1 / v) + (-a) / u := by
    rw [div_le_iff₀ hv0]
    calc b ≤ v * (a ^ (1 / u) * b ^ (1 / v)) + (-v) / u * a := hgm
      _ = (a ^ (1 / u) * b ^ (1 / v) + (-a) / u) * v := by ring
  rw [neg_div] at hdiv
  linarith

/-- Reverse-exponent Young inequality for `u < 1`, `v < 1`, `1 / u + 1 / v = 1`, `0 < a`, and
`0 < b`. -/
theorem rpow_mul_rpow_ge_add_div {u v a b : ℝ} (hu : u < 1) (hv : v < 1) (huv : 1 / u + 1 / v = 1)
    (ha : 0 < a) (hb : 0 < b) :
    a / u + b / v ≤ a ^ (1 / u) * b ^ (1 / v) := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at huv
    linarith
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at huv
    linarith
  rcases hu0.lt_or_gt with hu_neg | hu_pos
  · have hv_gt : 1 < 1 / v := by linarith [div_neg_of_pos_of_neg one_pos hu_neg]
    have hv_pos : 0 < v := one_div_pos.1 (zero_lt_one.trans hv_gt)
    exact rpow_mul_rpow_ge_add_div_nonneg hu_neg hv_pos hv huv ha hb.le
  · have hu_gt : 1 < 1 / u := (one_lt_div hu_pos).2 hu
    have hv_neg' : 1 / v < 0 := by linarith
    have hv_neg : v < 0 := one_div_neg.1 hv_neg'
    rw [add_comm (a / u), mul_comm (a ^ (1 / u))]
    exact rpow_mul_rpow_ge_add_div_nonneg hv_neg hu_pos hu (add_comm (1 / v) (1 / u) ▸ huv)
      hb ha.le

end ReverseYoung

end Papers.arxiv_2412_15546
