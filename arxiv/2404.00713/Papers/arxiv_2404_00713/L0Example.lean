module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqing Jia, Ashley Prater-Bennette, Lixin
   Shen, "Computing Proximity Operators of Scale and Signed Permutation Invariant Functions",
   arXiv:2404.00713v1, https://arxiv.org/abs/2404.00713. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_00713/README.md.
-/

public import Papers.arxiv_2404_00713.WRD

import PaperLib.Optimization.Nonconvex.ProximalAlternating.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The $\ell_0$ Norm Proximity Operator and WRD Example

This module formalizes the $\ell_0$ quasi-norm example from Section 2 of
*Computing Proximity Operators of Scale and Signed Permutation Invariant Functions*
(`arXiv:2404.00713v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_00713.l0EReal`, `Papers.arxiv_2404_00713.isScaleInvariant_l0EReal`,
  `Papers.arxiv_2404_00713.isSignedPermInvariant_l0EReal`,
  `Papers.arxiv_2404_00713.lowerSemicontinuous_l0EReal`,
  `Papers.arxiv_2404_00713.isProperLsc_l0EReal`,
  `Papers.arxiv_2404_00713.nonempty_proxOp_l0EReal`:
  scale invariance, signed permutation invariance, $\Gamma(\mathbb{R}^n)$ membership, and
  proximity operator nonemptiness for the $\ell_0$ quasi-norm.
- `Papers.arxiv_2404_00713.mem_proxOp_l0Norm_iff`:
  closed-form coordinatewise characterization of $\mathrm{prox}_{\frac{1}{\rho}\|\cdot\|_0}(x)$.
- `Papers.arxiv_2404_00713.restrictVec`,
  `Papers.arxiv_2404_00713.isMinOn_wrdG_l0Norm_iff`,
  `Papers.arxiv_2404_00713.isMinOn_wrdG_l0Norm_lt_iff`,
  `Papers.arxiv_2404_00713.isMinOn_wrdG_l0Norm_eq_head_iff`,
  `Papers.arxiv_2404_00713.isMinOn_wrdG_l0Norm_gt_no_eq_iff`,
  `Papers.arxiv_2404_00713.isMinOn_wrdG_l0Norm_gt_with_eq_iff`,
  `Papers.arxiv_2404_00713.wrdF_l0Norm_dStep_diff`:
  full WRD $\vw$-step and $d$-step characterization for `l0EReal n`.

## Source correspondence

Corresponds to `\label{example:Haar}` in Section 2 of
`MP_Main.tex`.

## Formalization Notes

- In `\label{example:Haar}`, the $\vw$-step formula omits ties at $x_1 < \sqrt{2/\rho}$, omits the
  boundary cases $p = n$ and $k = n$ in branches 2 and 3, indexes $S \subseteq [p]$ with
  $|S| \ge 1$ instead of all subsets $S$ (including $S = \emptyset$) of the plateau
  $\{k + 1, \dots, k + p\}$ with $k + p \le n$ in branch 4, and the $d$-step difference formula
  gives $1$ rather than $0$ at $\vx = \mathbf{0}$.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2404_00713

section L0Example

variable {n : ℕ}

/-- The $\ell_0$ quasi-norm as an `EReal`-valued function. -/
noncomputable def l0EReal (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (EuclideanSpace.l0Norm x : EReal)

lemma l0EReal_def (x : EuclideanSpace ℝ (Fin n)) :
    l0EReal n x = (EuclideanSpace.l0Norm x : EReal) := rfl

theorem isScaleInvariant_l0EReal (n : ℕ) : IsScaleInvariant (l0EReal n) := by
  intro α hα x; simp [l0EReal_def, EuclideanSpace.l0Norm_smul_of_ne_zero hα.ne']

theorem isSignedPermInvariant_l0EReal (n : ℕ) : IsSignedPermInvariant (l0EReal n) := by
  intro p x; simp [l0EReal_def, l0Norm_signedPermAct]

theorem lowerSemicontinuous_l0EReal (n : ℕ) : LowerSemicontinuous (l0EReal n) := by
  classical
  intro x y hy
  induction y with
  | bot => exact Filter.Eventually.of_forall fun _ ↦ bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot _)
  | top => exact False.elim (not_top_lt hy)
  | coe r =>
    have hrx : r < (EuclideanSpace.l0Norm x : ℝ) := by
      simpa [l0EReal_def] using EReal.coe_lt_coe_iff.mp hy
    let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ x i ≠ 0)
    by_cases hS : S.Nonempty
    · obtain ⟨i₀, hi₀, hmin⟩ := S.exists_min_image (fun i ↦ |x i|) hS
      have hδ_pos : 0 < |x i₀| := abs_pos.mpr (by simpa [S] using hi₀)
      filter_upwards [Metric.ball_mem_nhds x hδ_pos] with z hz
      have hsub : S ⊆ Finset.univ.filter (fun i : Fin n ↦ z i ≠ 0) := fun i hi ↦ by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun hzi ↦ ?_⟩
        have h1 : |z i - x i| ≤ ‖z - x‖ := by
          simpa [Real.norm_eq_abs] using (EuclideanSpace.abs_apply_le_pi_norm (z - x) i).trans
            (EuclideanSpace.pi_norm_le_norm (z - x))
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have hdist : |z i - x i| < |x i₀| := h1.trans_lt hz
        rw [hzi, zero_sub, abs_neg] at hdist
        exact not_lt_of_ge (hmin i hi) hdist
      have hcard : EuclideanSpace.l0Norm x ≤ EuclideanSpace.l0Norm z := by
        rw [EuclideanSpace.l0Norm_def, EuclideanSpace.l0Norm_def]
        exact Finset.card_le_card hsub
      have hle_real : (EuclideanSpace.l0Norm x : ℝ) ≤ (EuclideanSpace.l0Norm z : ℝ) :=
        Nat.cast_le.mpr hcard
      change (r : EReal) < l0EReal n z
      rw [l0EReal_def]
      exact_mod_cast lt_of_lt_of_le hrx hle_real
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      have hl0_zero : EuclideanSpace.l0Norm x = 0 := by
        rw [EuclideanSpace.l0Norm_def]; simp [S] at hS; simp [hS]
      rw [hl0_zero, Nat.cast_zero] at hrx
      refine Filter.Eventually.of_forall fun z ↦ ?_
      change (r : EReal) < l0EReal n z
      rw [l0EReal_def]
      exact_mod_cast lt_of_lt_of_le hrx (Nat.cast_nonneg (EuclideanSpace.l0Norm z))

theorem isProperLsc_l0EReal (n : ℕ) : IsProperLsc (l0EReal n) :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩, lowerSemicontinuous_l0EReal n⟩

theorem nonempty_proxOp_l0EReal {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin n)) :
    (proxOp (l0EReal n) lam x).Nonempty :=
  PaperLib.Optimization.nonempty_moreauYosidaResolvent_of_bddBelow (Real.toNNReal_pos.mpr hlam)
    (fun _ ↦ EReal.coe_ne_bot _) ⟨0, EReal.coe_ne_top _⟩ (lowerSemicontinuous_l0EReal n)
    ⟨0, fun z ↦ by change ((0 : ℝ) : EReal) ≤ l0EReal n z; rw [l0EReal_def]; exact_mod_cast
      Nat.cast_nonneg (EuclideanSpace.l0Norm z)⟩ x

private lemma l0Coord_opt_iff {ρ : ℝ} (hρ : 0 < ρ) (a b : ℝ) :
    (∀ t : ℝ, ρ / 2 * (b - a) ^ 2 + (if b = 0 then (0 : ℝ) else 1) ≤
      ρ / 2 * (t - a) ^ 2 + (if t = 0 then (0 : ℝ) else 1)) ↔
      (Real.sqrt (2 / ρ) < |a| → b = a) ∧
      (|a| = Real.sqrt (2 / ρ) → b = 0 ∨ b = a) ∧
      (|a| < Real.sqrt (2 / ρ) → b = 0) := by
  have hc_pos : 0 < Real.sqrt (2 / ρ) := Real.sqrt_pos.mpr (div_pos two_pos hρ)
  have hc_sq : Real.sqrt (2 / ρ) ^ 2 = 2 / ρ := Real.sq_sqrt (div_pos two_pos hρ).le
  have hrho_c : ρ / 2 * Real.sqrt (2 / ρ) ^ 2 = 1 := by rw [hc_sq]; field_simp [hρ.ne']
  have h1_lt : 1 < ρ / 2 * a ^ 2 ↔ Real.sqrt (2 / ρ) < |a| := by
    rw [← sq_abs a]
    constructor <;> intro h
    · by_contra hle; push Not at hle
      have : |a| ^ 2 ≤ Real.sqrt (2 / ρ) ^ 2 := sq_le_sq' (by linarith [abs_nonneg a]) hle
      nlinarith
    · have : Real.sqrt (2 / ρ) ^ 2 < |a| ^ 2 := sq_lt_sq' (by linarith) h
      nlinarith
  have h1_eq : 1 = ρ / 2 * a ^ 2 ↔ |a| = Real.sqrt (2 / ρ) := by
    constructor <;> intro h
    · have hmul : ρ / 2 * a ^ 2 = ρ / 2 * Real.sqrt (2 / ρ) ^ 2 := by rw [hrho_c, ← h]
      have hsq : a ^ 2 = Real.sqrt (2 / ρ) ^ 2 := mul_left_cancel₀ (half_pos hρ).ne' hmul
      exact ((sq_eq_sq_iff_abs_eq_abs a (Real.sqrt (2 / ρ))).mp hsq).trans (abs_of_pos hc_pos)
    · have hsq : a ^ 2 = Real.sqrt (2 / ρ) ^ 2 := by rw [← sq_abs a, h]
      rw [hsq, hrho_c]
  have h1_gt : ρ / 2 * a ^ 2 < 1 ↔ |a| < Real.sqrt (2 / ρ) := by
    rcases lt_trichotomy |a| (Real.sqrt (2 / ρ)) with hlt | heq | hgt
    · refine ⟨fun _ ↦ hlt, fun _ ↦ ?_⟩
      have hsq : |a| ^ 2 < Real.sqrt (2 / ρ) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg a]) hlt
      rw [sq_abs] at hsq; nlinarith
    · have hval : ρ / 2 * a ^ 2 = 1 := (h1_eq.mpr heq).symm
      exact ⟨fun h ↦ by linarith, fun h ↦ absurd heq h.ne⟩
    · exact ⟨fun h ↦ by linarith [h1_lt.mpr hgt], fun h ↦ absurd h hgt.asymm⟩
  constructor
  · intro hmin
    refine ⟨fun hgt ↦ ?_, fun heq ↦ ?_, fun hlt ↦ ?_⟩
    · have ha0 : a ≠ 0 := fun ha ↦ by rw [ha, abs_zero] at hgt; linarith
      have h0 := hmin 0; have ha := hmin a
      simp only [zero_sub, neg_sq, ↓reduceIte, add_zero, sub_self, zero_pow two_ne_zero,
        mul_zero, ha0, zero_add] at h0 ha
      have hb0 : b ≠ 0 := fun hb ↦ by
        rw [hb, zero_sub, neg_sq, ite_eq_left rfl, add_zero] at ha; linarith [h1_lt.mpr hgt]
      rw [ite_eq_right hb0] at ha
      have hsq0 : (b - a) ^ 2 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (half_pos hρ)) (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · have ha0 : a ≠ 0 := fun ha ↦ by rw [ha, abs_zero] at heq; linarith
      by_cases hb0 : b = 0
      · left; exact hb0
      · right
        have ha := hmin a
        simp only [sub_self, zero_pow two_ne_zero, mul_zero, ha0, ↓reduceIte, zero_add] at ha
        rw [ite_eq_right hb0] at ha
        have hsq0 : (b - a) ^ 2 = 0 :=
          le_antisymm (nonpos_of_mul_nonpos_right (by linarith) (half_pos hρ)) (sq_nonneg _)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · have h0 := hmin 0
      simp only [zero_sub, neg_sq, ↓reduceIte, add_zero] at h0
      by_contra hb0
      rw [ite_eq_right hb0] at h0
      have hge1 : 1 ≤ ρ / 2 * (b - a) ^ 2 + 1 :=
        le_add_of_nonneg_left (mul_nonneg (half_pos hρ).le (sq_nonneg _))
      linarith [h1_gt.mpr hlt]
  · rintro ⟨hgt, heq, hlt⟩ t
    rcases lt_trichotomy |a| (Real.sqrt (2 / ρ)) with ha_lt | ha_eq | ha_gt
    · rw [hlt ha_lt, zero_sub, neg_sq, ite_eq_left rfl, add_zero]
      by_cases ht0 : t = 0
      · simp [ht0]
      · rw [ite_eq_right ht0]
        linarith [h1_gt.mpr ha_lt, mul_nonneg (half_pos hρ).le (sq_nonneg (t - a))]
    · have ha0 : a ≠ 0 := fun ha ↦ by rw [ha, abs_zero] at ha_eq; linarith
      have hval : ρ / 2 * a ^ 2 = 1 := (h1_eq.mpr ha_eq).symm
      have hleft : ρ / 2 * (b - a) ^ 2 + (if b = 0 then (0 : ℝ) else 1) = 1 := by
        rcases heq ha_eq with rfl | rfl <;> simp [hval, ha0]
      rw [hleft]
      by_cases ht0 : t = 0
      · simp [ht0, hval]
      · rw [ite_eq_right ht0]
        exact le_add_of_nonneg_left (mul_nonneg (half_pos hρ).le (sq_nonneg _))
    · have ha0 : a ≠ 0 := fun ha ↦ by rw [ha, abs_zero] at ha_gt; linarith
      rw [hgt ha_gt, sub_self, zero_pow two_ne_zero, mul_zero, ite_eq_right ha0, zero_add]
      by_cases ht0 : t = 0
      · rw [ht0, zero_sub, neg_sq, ite_eq_left rfl, add_zero]; exact (h1_lt.mpr ha_gt).le
      · rw [ite_eq_right ht0]
        exact le_add_of_nonneg_left (mul_nonneg (half_pos hρ).le (sq_nonneg _))

/-- Coordinatewise characterization of the proximity operator of `l0Norm`. -/
theorem mem_proxOp_l0Norm_iff {ρ : ℝ} (hρ : 0 < ρ) (x u : EuclideanSpace ℝ (Fin n)) :
    u ∈ proxOp (l0EReal n) (1 / ρ) x ↔
      ∀ i : Fin n,
        (Real.sqrt (2 / ρ) < |x i| → u i = x i) ∧
        (|x i| = Real.sqrt (2 / ρ) → u i = 0 ∨ u i = x i) ∧
        (|x i| < Real.sqrt (2 / ρ) → u i = 0) := by
  classical
  rw [mem_proxOp_inv_iff hρ, isMinOn_univ_iff]
  have hobj : ∀ v : EuclideanSpace ℝ (Fin n),
      ((ρ / 2 * ‖v - x‖ ^ 2 : ℝ) : EReal) + l0EReal n v =
        ((∑ i : Fin n, (ρ / 2 * (v i - x i) ^ 2 +
          if v i = 0 then (0 : ℝ) else 1) : ℝ) : EReal) := by
    intro v
    rw [l0EReal_def, ← EReal.coe_natCast, ← EReal.coe_add]
    congr 1
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, EuclideanSpace.l0Norm_def]
    have hl0 : ((Finset.univ.filter (fun i : Fin n ↦ v i ≠ 0)).card : ℝ) =
        ∑ i : Fin n, (if v i = 0 then (0 : ℝ) else 1) := by
      have h1 : ((Finset.univ.filter (fun i : Fin n ↦ v i ≠ 0)).card : ℝ) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ v i ≠ 0), (1 : ℝ) := by simp
      rw [h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : v i = 0 <;> simp [hi]
    rw [hl0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ρ / 2 * (v i - x i) ^ 2 + _ = _
    rfl
  simp_rw [hobj, EReal.coe_le_coe_iff]
  constructor
  · intro hmin i
    refine (l0Coord_opt_iff hρ (x i) (u i)).mp fun t ↦ ?_
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ if j = i then t else u j
    have hle_diff := sub_nonneg.mpr (hmin v)
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i] at hle_diff
    · simp only [v, ↓reduceIte] at hle_diff; linarith
    · intro j _ hj; simp [v, hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro hcoord v
    exact Finset.sum_le_sum fun i _ ↦ (l0Coord_opt_iff hρ (x i) (u i)).mpr (hcoord i) (v i)

/-- Restricting `x` to coordinates in `S : Finset (Fin n)`. -/
def restrictVec (x : EuclideanSpace ℝ (Fin n)) (S : Finset (Fin n)) :
    EuclideanSpace ℝ (Fin n) := by
  classical exact WithLp.toLp 2 fun i : Fin n ↦ if i ∈ S then x i else 0

lemma restrictVec_apply (x : EuclideanSpace ℝ (Fin n)) (S : Finset (Fin n)) (i : Fin n) :
    restrictVec x S i = if i ∈ S then x i else 0 := by classical rfl

@[simp] lemma norm_sq_restrictVec (x : EuclideanSpace ℝ (Fin n)) (S : Finset (Fin n)) :
    ‖restrictVec x S‖ ^ 2 = ∑ i ∈ S, (x i) ^ 2 := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq]
  change ∑ i : Fin n, (if i ∈ S then x i else 0) ^ 2 = ∑ i ∈ S, (x i) ^ 2
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  · intro i _ hi; simp [hi]

@[simp] lemma inner_restrictVec (x : EuclideanSpace ℝ (Fin n)) (S : Finset (Fin n)) :
    ⟪x, restrictVec x S⟫_ℝ = ∑ i ∈ S, (x i) ^ 2 := by
  classical
  rw [PiLp.inner_apply, ← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    change restrictVec x S i * x i = x i ^ 2
    simp [restrictVec_apply, hi]; ring
  · intro i _ hi
    change restrictVec x S i * x i = 0
    simp [restrictVec_apply, hi]

private lemma wrdG_l0_eval (ρ : ℝ) (x w : EuclideanSpace ℝ (Fin n)) :
    wrdG (l0EReal n) ρ x w =
      ((-(ρ / 2) * ⟪x, w⟫_ℝ ^ 2 + (EuclideanSpace.l0Norm w : ℝ) : ℝ) : EReal) := by
  rw [wrdG_def, l0EReal_def, ← EReal.coe_natCast, ← EReal.coe_add]

private lemma restrictVec_unit_mem {x : EuclideanSpace ℝ (Fin n)} {S : Finset (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hpos : ∀ i ∈ S, 0 < x i) (hSne : S.Nonempty) :
    (‖restrictVec x S‖)⁻¹ • restrictVec x S ∈ unitSpherePlus n := by
  classical
  have hnorm_pos : 0 < ‖restrictVec x S‖ := by
    rw [norm_pos_iff]; intro h0
    obtain ⟨i, hi⟩ := hSne
    have hi0 : restrictVec x S i = 0 := by rw [h0]; rfl
    rw [restrictVec_apply, ite_eq_left hi] at hi0
    exact (hpos i hi).ne' hi0
  have hunit : ‖(‖restrictVec x S‖)⁻¹ • restrictVec x S‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
    exact inv_mul_cancel₀ hnorm_pos.ne'
  refine ⟨hunit, fun i ↦ ?_⟩
  change 0 ≤ (‖restrictVec x S‖)⁻¹ * restrictVec x S i
  rw [restrictVec_apply]
  split_ifs
  · exact mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (hx i)
  · simp

private lemma wrdG_l0_restrictVec {ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)} {S : Finset (Fin n)}
    (hpos : ∀ i ∈ S, 0 < x i) (hSne : S.Nonempty) :
    -(ρ / 2) * ⟪x, (‖restrictVec x S‖)⁻¹ • restrictVec x S⟫_ℝ ^ 2 +
      (EuclideanSpace.l0Norm ((‖restrictVec x S‖)⁻¹ • restrictVec x S) : ℝ) =
      ∑ i ∈ S, (1 - ρ / 2 * (x i) ^ 2) := by
  classical
  have hnorm_pos : 0 < ‖restrictVec x S‖ := by
    rw [norm_pos_iff]; intro h0
    obtain ⟨i, hi⟩ := hSne
    have hi0 : restrictVec x S i = 0 := by rw [h0]; rfl
    rw [restrictVec_apply, ite_eq_left hi] at hi0
    exact (hpos i hi).ne' hi0
  have hl0 : EuclideanSpace.l0Norm ((‖restrictVec x S‖)⁻¹ • restrictVec x S) = S.card := by
    rw [EuclideanSpace.l0Norm_smul_of_ne_zero (inv_ne_zero hnorm_pos.ne'),
      EuclideanSpace.l0Norm_def]
    refine congrArg Finset.card ?_
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, restrictVec_apply]
    exact ⟨fun h ↦ by by_contra hiS; simp [hiS] at h,
      fun hiS ↦ by rw [ite_eq_left hiS]; exact (hpos i hiS).ne'⟩
  rw [hl0, real_inner_smul_right, inner_restrictVec, mul_pow, inv_pow, norm_sq_restrictVec]
  have hsum_pos : 0 < ∑ i ∈ S, (x i) ^ 2 := by
    rw [← norm_sq_restrictVec]; exact sq_pos_of_pos hnorm_pos
  have hsq : (∑ i ∈ S, (x i) ^ 2)⁻¹ * (∑ i ∈ S, (x i) ^ 2) ^ 2 = ∑ i ∈ S, (x i) ^ 2 := by
    field_simp [hsum_pos.ne']
  rw [hsq]
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  ring

private lemma wrdG_l0_lower_bound {ρ : ℝ} (hρ : 0 < ρ) (x : EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ unitSphere n) :
    let S := Finset.univ.filter (fun i : Fin n ↦ w i ≠ 0)
    ∑ i ∈ S, (1 - ρ / 2 * (x i) ^ 2) ≤ -(ρ / 2) * ⟪x, w⟫_ℝ ^ 2 + (EuclideanSpace.l0Norm w : ℝ) ∧
      ((-(ρ / 2) * ⟪x, w⟫_ℝ ^ 2 + (EuclideanSpace.l0Norm w : ℝ) =
        ∑ i ∈ S, (1 - ρ / 2 * (x i) ^ 2)) ↔
        ∀ i ∈ S, x i = ⟪x, w⟫_ℝ * w i) := by
  classical
  intro S
  have hsum_w : ∑ i ∈ S, (w i) ^ 2 = 1 := by
    have hnorm : ‖w‖ ^ 2 = 1 := by rw [mem_unitSphere_iff.mp hw, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_subset (Finset.subset_univ S)] at hnorm
    · exact hnorm
    · intro i _ hiS; simp [show w i = 0 by simpa [S] using hiS]
  have hinner_eq : ⟪x, w⟫_ℝ = ∑ i ∈ S, x i * w i := by
    rw [PiLp.inner_apply, ← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; change w i * x i = x i * w i; ring
    · intro i _ hiS; change w i * x i = 0; simp [show w i = 0 by simpa [S] using hiS]
  have hlagrange : ∑ i ∈ S, (x i - ⟪x, w⟫_ℝ * w i) ^ 2 =
      (∑ i ∈ S, (x i) ^ 2) - ⟪x, w⟫_ℝ ^ 2 := by
    have hexp : ∑ i ∈ S, (x i - ⟪x, w⟫_ℝ * w i) ^ 2 =
        (∑ i ∈ S, (x i) ^ 2) - 2 * ⟪x, w⟫_ℝ * (∑ i ∈ S, x i * w i) +
          ⟪x, w⟫_ℝ ^ 2 * (∑ i ∈ S, (w i) ^ 2) := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl ?_) ?_
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hexp, ← hinner_eq, hsum_w]; ring
  have hl0 : (EuclideanSpace.l0Norm w : ℝ) = S.card := by rw [EuclideanSpace.l0Norm_def]
  have hsum_score : ∑ i ∈ S, (1 - ρ / 2 * (x i) ^ 2) =
      -(ρ / 2) * (∑ i ∈ S, (x i) ^ 2) + S.card := by
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    ring
  have hsq_nn : 0 ≤ ∑ i ∈ S, (x i - ⟪x, w⟫_ℝ * w i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle_sq : ⟪x, w⟫_ℝ ^ 2 ≤ ∑ i ∈ S, (x i) ^ 2 := by linarith
  rw [hl0, hsum_score]
  refine ⟨?_, ⟨fun heq i hi ↦ ?_, fun hall ↦ ?_⟩⟩
  · nlinarith
  · have h0 : ∑ j ∈ S, (x j - ⟪x, w⟫_ℝ * w j) ^ 2 = 0 := by
      have hmul : ρ / 2 * (∑ j ∈ S, (x j) ^ 2 - ⟪x, w⟫_ℝ ^ 2) = 0 := by linarith
      rw [← hlagrange] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (half_pos hρ).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0 i hi))
  · have h0 : ∑ i ∈ S, (x i - ⟪x, w⟫_ℝ * w i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hall i hi, sub_self, zero_pow two_ne_zero]
    have hsq_eq : ⟪x, w⟫_ℝ ^ 2 = ∑ i ∈ S, (x i) ^ 2 := by linarith
    rw [hsq_eq]

private lemma sum_score_split (K E S : Finset (Fin n)) (score : Fin n → ℝ)
    (hdisj : Disjoint K E) :
    ∑ i ∈ S, score i =
      (∑ i ∈ S ∩ K, score i) + (∑ i ∈ S ∩ E, score i) + (∑ i ∈ S \ (K ∪ E), score i) := by
  classical
  have hU1 : S = (S ∩ (K ∪ E)) ∪ (S \ (K ∪ E)) := by
    ext i; by_cases hi : i ∈ S <;> simp [hi]
  have hU2 : S ∩ (K ∪ E) = (S ∩ K) ∪ (S ∩ E) := Finset.inter_union_distrib_left S K E
  have hd1 : Disjoint (S ∩ (K ∪ E)) (S \ (K ∪ E)) := Finset.disjoint_left.mpr fun i h1 h2 ↦
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hd2 : Disjoint (S ∩ K) (S ∩ E) :=
    hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
  conv_lhs => rw [hU1]
  rw [Finset.sum_union hd1, hU2, Finset.sum_union hd2]

private lemma sum_K_split (K S : Finset (Fin n)) (score : Fin n → ℝ) :
    ∑ i ∈ K, score i = (∑ i ∈ S ∩ K, score i) + ∑ i ∈ K \ (S ∩ K), score i := by
  rw [← Finset.sum_union Finset.disjoint_sdiff]
  congr 1
  exact (Finset.union_sdiff_of_subset Finset.inter_subset_right).symm

private lemma supp_nonempty_of_unitSphere {w : EuclideanSpace ℝ (Fin n)} (hw : w ∈ unitSphere n) :
    (Finset.univ.filter (fun i : Fin n ↦ w i ≠ 0)).Nonempty := by
  classical
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hw0 : w = 0 := by
    ext i; by_contra hi
    have : i ∈ Finset.univ.filter (fun i : Fin n ↦ w i ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hne] at this; exact Finset.notMem_empty i this
  have h1 := hw; rw [mem_unitSphere_iff, hw0, norm_zero] at h1; norm_num at h1

/-- Unified WRD $\vw$-step characterization for `l0EReal n` on `x ∈ monotoneCone n`. -/
theorem isMinOn_wrdG_l0Norm_iff [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x w : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n) :
    (w ∈ unitSpherePlus n ∧ IsMinOn (wrdG (l0EReal n) ρ x) (unitSpherePlus n) w) ↔
      let c := Real.sqrt (2 / ρ)
      let K := Finset.univ.filter (fun i : Fin n ↦ c < x i)
      let E := Finset.univ.filter (fun i : Fin n ↦ x i = c)
      (K = ∅ ∧ E = ∅ ∧ ∃ i : Fin n, x i = x 0 ∧ w = EuclideanSpace.single i 1) ∨
      ((K.Nonempty ∨ E.Nonempty) ∧
        ∃ S : Finset (Fin n), S ⊆ E ∧ (K ∪ S).Nonempty ∧
          w = (‖restrictVec x (K ∪ S)‖)⁻¹ • restrictVec x (K ∪ S)) := by
  classical
  let c : ℝ := Real.sqrt (2 / ρ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (div_pos two_pos hρ)
  have hrho_c : ρ / 2 * c ^ 2 = 1 := by
    rw [Real.sq_sqrt (div_pos two_pos hρ).le]; field_simp [hρ.ne']
  let K : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ c < x i)
  let E : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ x i = c)
  let score : Fin n → ℝ := fun i ↦ 1 - ρ / 2 * (x i) ^ 2
  have hscore_neg : ∀ i ∈ K, score i < 0 := fun i hi ↦ by
    have hxi := (Finset.mem_filter.mp hi).2
    have hsq : c ^ 2 < (x i) ^ 2 := sq_lt_sq' (by linarith) hxi
    dsimp [score]; nlinarith
  have hscore_zero : ∀ i ∈ E, score i = 0 := fun i hi ↦ by
    dsimp [score]; rw [(Finset.mem_filter.mp hi).2, hrho_c, sub_self]
  have hscore_pos : ∀ i ∉ K ∪ E, 0 < score i := fun i hi ↦ by
    have hlt : x i < c := lt_of_le_of_ne
      (not_lt.mp fun h ↦
        hi (Finset.mem_union_left E (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)))
      (fun h ↦ hi (Finset.mem_union_right K (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)))
    have hsq : (x i) ^ 2 < c ^ 2 := sq_lt_sq' (by linarith [hx.1 i]) hlt
    dsimp [score]; nlinarith
  have hdisj : Disjoint K E := Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ h1.ne' h2
  by_cases hKE : K.Nonempty ∨ E.Nonempty
  · have hminVal : ∀ v ∈ unitSpherePlus n,
        ((∑ i ∈ K, score i : ℝ) : EReal) ≤ wrdG (l0EReal n) ρ x v := by
      intro v hv
      rw [wrdG_l0_eval, EReal.coe_le_coe_iff]
      let S := Finset.univ.filter (fun i : Fin n ↦ v i ≠ 0)
      have hlb := (wrdG_l0_lower_bound hρ x hv.1).1
      have hsp := sum_score_split K E S score hdisj
      have hKs := sum_K_split K S score
      have hrest : ∑ i ∈ K \ (S ∩ K), score i ≤ 0 :=
        Finset.sum_nonpos fun i hi ↦ (hscore_neg i (Finset.sdiff_subset hi)).le
      have h2 : ∑ i ∈ S ∩ E, score i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hscore_zero i (Finset.mem_inter.mp hi).2
      have h3 : 0 ≤ ∑ i ∈ S \ (K ∪ E), score i :=
        Finset.sum_nonneg fun i hi ↦ (hscore_pos i (Finset.mem_sdiff.mp hi).2).le
      linarith
    have hw_val_min : ∀ S : Finset (Fin n), S ⊆ E → (K ∪ S).Nonempty →
        (‖restrictVec x (K ∪ S)‖)⁻¹ • restrictVec x (K ∪ S) ∈ unitSpherePlus n ∧
          wrdG (l0EReal n) ρ x ((‖restrictVec x (K ∪ S)‖)⁻¹ • restrictVec x (K ∪ S)) =
            ((∑ i ∈ K, score i : ℝ) : EReal) := by
      intro S hSE hKSne
      have hpos : ∀ i ∈ K ∪ S, 0 < x i := fun i hi ↦ by
        rcases Finset.mem_union.mp hi with hiK | hiS
        · exact hc_pos.trans (Finset.mem_filter.mp hiK).2
        · exact (Finset.mem_filter.mp (hSE hiS)).2 ▸ hc_pos
      refine ⟨restrictVec_unit_mem hx.1 hpos hKSne, ?_⟩
      rw [wrdG_l0_eval, wrdG_l0_restrictVec hpos hKSne]
      congr 1
      rw [Finset.sum_union (hdisj.mono_right hSE)]
      have hS0 : ∑ i ∈ S, score i = 0 := Finset.sum_eq_zero fun i hi ↦ hscore_zero i (hSE hi)
      dsimp [score] at hS0 ⊢; linarith
    have hmin_eq : ∃ v₀ ∈ unitSpherePlus n,
        wrdG (l0EReal n) ρ x v₀ = ((∑ i ∈ K, score i : ℝ) : EReal) := by
      rcases hKE with hKne | hEne
      · obtain ⟨hv₀, heq⟩ := hw_val_min ∅ (Finset.empty_subset E) (by simpa using hKne)
        exact ⟨_, hv₀, heq⟩
      · obtain ⟨hv₀, heq⟩ := hw_val_min E le_rfl (by simp [hEne])
        exact ⟨_, hv₀, heq⟩
    constructor
    · rintro ⟨hw, hmin⟩
      right; refine ⟨hKE, ?_⟩
      obtain ⟨v₀, hv₀, hv₀_eq⟩ := hmin_eq
      have hw_eq_min : wrdG (l0EReal n) ρ x w = ((∑ i ∈ K, score i : ℝ) : EReal) :=
        le_antisymm (hv₀_eq ▸ hmin hv₀) (hminVal w hw)
      let Sw := Finset.univ.filter (fun i : Fin n ↦ w i ≠ 0)
      have hSw_ne : Sw.Nonempty := supp_nonempty_of_unitSphere hw.1
      have hsp := sum_score_split K E Sw score hdisj
      have hKs := sum_K_split K Sw score
      have h2 : ∑ i ∈ Sw ∩ E, score i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ hscore_zero i (Finset.mem_inter.mp hi).2
      have h3 : 0 ≤ ∑ i ∈ Sw \ (K ∪ E), score i :=
        Finset.sum_nonneg fun i hi ↦ (hscore_pos i (Finset.mem_sdiff.mp hi).2).le
      have hrest : ∑ i ∈ K \ (Sw ∩ K), score i ≤ 0 :=
        Finset.sum_nonpos fun i hi ↦ (hscore_neg i (Finset.sdiff_subset hi)).le
      have hlb := (wrdG_l0_lower_bound hρ x hw.1).1
      rw [wrdG_l0_eval, EReal.coe_eq_coe_iff] at hw_eq_min
      have hlb_eq : -(ρ / 2) * ⟪x, w⟫_ℝ ^ 2 + (EuclideanSpace.l0Norm w : ℝ) =
          ∑ i ∈ Sw, score i := by
        linarith
      have hK_sub : K ⊆ Sw := fun i hiK ↦ by
        by_contra hiSw
        have hi_diff : i ∈ K \ (Sw ∩ K) :=
          Finset.mem_sdiff.mpr ⟨hiK, fun h ↦ hiSw (Finset.mem_inter.mp h).1⟩
        have hlt0 : ∑ j ∈ K \ (Sw ∩ K), score j < 0 :=
          Finset.sum_neg' (fun j hj ↦ (hscore_neg j (Finset.sdiff_subset hj)).le)
            ⟨i, hi_diff, hscore_neg i hiK⟩
        linarith
      have hSw_sub : Sw ⊆ K ∪ E := fun i hiSw ↦ by
        by_contra hiKE
        have hpos3 : 0 < ∑ j ∈ Sw \ (K ∪ E), score j :=
          Finset.sum_pos' (fun j hj ↦ (hscore_pos j (Finset.mem_sdiff.mp hj).2).le)
            ⟨i, Finset.mem_sdiff.mpr ⟨hiSw, hiKE⟩, hscore_pos i hiKE⟩
        linarith
      let S := Sw ∩ E
      have hSw_eq : Sw = K ∪ S := by
        ext i; simp only [S, Finset.mem_union, Finset.mem_inter]
        exact ⟨fun hi ↦ (Finset.mem_union.mp (hSw_sub hi)).elim Or.inl fun h ↦ Or.inr ⟨hi, h⟩,
          fun h ↦ h.elim (fun hi ↦ hK_sub hi) fun ⟨hi, _⟩ ↦ hi⟩
      have hcoord : ∀ i ∈ Sw, x i = ⟪x, w⟫_ℝ * w i :=
        (wrdG_l0_lower_bound hρ x hw.1).2.mp hlb_eq
      have hSw_pos : ∀ i ∈ Sw, 0 < x i := fun i hi ↦ by
        rcases Finset.mem_union.mp (hSw_sub hi) with hiK | hiE
        · exact hc_pos.trans (Finset.mem_filter.mp hiK).2
        · exact (Finset.mem_filter.mp hiE).2 ▸ hc_pos
      have hvec : restrictVec x Sw = ⟪x, w⟫_ℝ • w := by
        ext i; rw [restrictVec_apply, PiLp.smul_apply, smul_eq_mul]
        split_ifs with hi
        · exact hcoord i hi
        · rw [show w i = 0 by simpa [Sw] using hi, mul_zero]
      have hnorm_eq : ‖restrictVec x Sw‖ = ⟪x, w⟫_ℝ := by
        rw [hvec, norm_smul, Real.norm_of_nonneg (inner_nonneg_of_mem_orthant hx.1 hw.2),
          mem_unitSphere_iff.mp hw.1, mul_one]
      have hnorm_pos : 0 < ‖restrictVec x Sw‖ := by
        obtain ⟨i, hi⟩ := hSw_ne; rw [norm_pos_iff]; intro h0
        have hi0 : restrictVec x Sw i = 0 := by rw [h0]; rfl
        rw [restrictVec_apply, ite_eq_left hi] at hi0; exact (hSw_pos i hi).ne' hi0
      have hinner_pos : 0 < ⟪x, w⟫_ℝ := hnorm_eq ▸ hnorm_pos
      have hw_eq : w = (‖restrictVec x Sw‖)⁻¹ • restrictVec x Sw := by
        rw [hnorm_eq, hvec, smul_smul, inv_mul_cancel₀ hinner_pos.ne', one_smul]
      exact ⟨S, Finset.inter_subset_right, hSw_eq ▸ hSw_ne, hSw_eq ▸ hw_eq⟩
    · rintro (⟨hK0, hE0, _⟩ | ⟨_, S, hSE, hKSne, rfl⟩)
      · exfalso
        rcases hKE with ⟨i, hi⟩ | ⟨i, hi⟩
        · exact absurd (hK0 ▸ hi) (Finset.notMem_empty i)
        · exact absurd (hE0 ▸ hi) (Finset.notMem_empty i)
      · obtain ⟨hw_mem, hw_eq⟩ := hw_val_min S hSE hKSne
        exact ⟨hw_mem, fun v hv ↦ hw_eq.symm ▸ hminVal v hv⟩
  · push Not at hKE
    have hK0 : K = ∅ := hKE.1
    have hE0 : E = ∅ := hKE.2
    have hscore_all_pos : ∀ i : Fin n, 0 < score i := fun i ↦
      hscore_pos i (by rw [hK0, hE0, Finset.empty_union]; exact Finset.notMem_empty i)
    have hscore_head_le : ∀ i : Fin n, score 0 ≤ score i := fun i ↦ by
      dsimp [score]
      have hsq : (x i) ^ 2 ≤ (x 0) ^ 2 :=
        sq_le_sq' (by linarith [hx.1 i, hx.1 0]) (hx.2 0 i (Fin.zero_le i))
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hsq (half_pos hρ).le) 1
    have hminVal : ∀ v ∈ unitSpherePlus n,
        ((score 0 : ℝ) : EReal) ≤ wrdG (l0EReal n) ρ x v := by
      intro v hv
      rw [wrdG_l0_eval, EReal.coe_le_coe_iff]
      let S := Finset.univ.filter (fun i : Fin n ↦ v i ≠ 0)
      obtain ⟨i₀, hi₀⟩ := supp_nonempty_of_unitSphere hv.1
      have hlb := (wrdG_l0_lower_bound hρ x hv.1).1
      have hsplit : ∑ i ∈ S, score i = score i₀ + ∑ i ∈ S.erase i₀, score i :=
        (Finset.add_sum_erase S score hi₀).symm
      have hrest : 0 ≤ ∑ i ∈ S.erase i₀, score i :=
        Finset.sum_nonneg fun i _ ↦ (hscore_all_pos i).le
      linarith [hscore_head_le i₀]
    have he0_mem : EuclideanSpace.single (0 : Fin n) (1 : ℝ) ∈ unitSpherePlus n :=
      ⟨by rw [mem_unitSphere_iff]; simp,
       fun i ↦ by by_cases hi : i = 0 <;> simp [PiLp.single_apply, hi]⟩
    have he0_val : wrdG (l0EReal n) ρ x (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) =
        ((score 0 : ℝ) : EReal) := by
      rw [wrdG_l0_eval, EuclideanSpace.l0Norm_single_of_ne_zero 0 (one_ne_zero : (1 : ℝ) ≠ 0),
        EuclideanSpace.inner_single_right]
      congr 1; simp only [starRingEnd_apply, star_trivial, one_mul, Nat.cast_one]
      dsimp [score]; ring
    constructor
    · rintro ⟨hw, hmin⟩
      left; refine ⟨hK0, hE0, ?_⟩
      have hw_eq : wrdG (l0EReal n) ρ x w = ((score 0 : ℝ) : EReal) :=
        le_antisymm (he0_val ▸ hmin he0_mem) (hminVal w hw)
      let Sw := Finset.univ.filter (fun i : Fin n ↦ w i ≠ 0)
      obtain ⟨i₀, hi₀⟩ := supp_nonempty_of_unitSphere hw.1
      rw [wrdG_l0_eval, EReal.coe_eq_coe_iff] at hw_eq
      have hlb := (wrdG_l0_lower_bound hρ x hw.1).1
      have hsplit : ∑ i ∈ Sw, score i = score i₀ + ∑ i ∈ Sw.erase i₀, score i :=
        (Finset.add_sum_erase Sw score hi₀).symm
      have hrest : 0 ≤ ∑ i ∈ Sw.erase i₀, score i :=
        Finset.sum_nonneg fun i _ ↦ (hscore_all_pos i).le
      have hscore_eq : score i₀ = score 0 := by linarith [hscore_head_le i₀]
      have hx_eq : x i₀ = x 0 := by
        have hsq : (x i₀) ^ 2 = (x 0) ^ 2 := by
          dsimp [score] at hscore_eq
          exact mul_left_cancel₀ (half_pos hρ).ne' (by linarith)
        simpa [abs_of_nonneg (hx.1 i₀), abs_of_nonneg (hx.1 0)] using
          (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
      have hrest0 : ∑ i ∈ Sw.erase i₀, score i = 0 := by linarith [hscore_head_le i₀]
      have hSw_sub : Sw = {i₀} := by
        ext j
        refine ⟨fun hj ↦ ?_, fun hj ↦ by rw [Finset.mem_singleton.mp hj]; exact hi₀⟩
        by_contra hji₀
        have hne : j ≠ i₀ := fun h ↦ hji₀ (Finset.mem_singleton.mpr h)
        have hpos : 0 < ∑ i ∈ Sw.erase i₀, score i :=
          Finset.sum_pos' (fun i _ ↦ (hscore_all_pos i).le)
            ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩, hscore_all_pos j⟩
        linarith
      have hw_single : w = EuclideanSpace.single i₀ 1 := by
        have hwi₀_pos : 0 < w i₀ := lt_of_le_of_ne (hw.2 i₀) (Ne.symm (Finset.mem_filter.mp hi₀).2)
        have hwi₀_sq : (w i₀) ^ 2 = 1 := by
          have hnorm := mem_unitSphere_iff.mp hw.1
          rw [← sq_eq_sq₀ (norm_nonneg w) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
            ← Finset.sum_subset (Finset.subset_univ Sw)] at hnorm
          · simpa [hSw_sub] using hnorm
          · intro j _ hjSw; simp [show w j = 0 by simpa [Sw] using hjSw]
        have hwi₀_one : w i₀ = 1 := by nlinarith
        ext j
        by_cases hj : j = i₀
        · subst hj; simp [hwi₀_one]
        · have hjSw : j ∉ Sw := by rw [hSw_sub]; exact Finset.notMem_singleton.mpr hj
          simp [show w j = 0 by simpa [Sw] using hjSw, hj]
      exact ⟨i₀, hx_eq, hw_single⟩
    · rintro (⟨_, _, i, hxi0, rfl⟩ | ⟨hKE', _⟩)
      · have hei_mem : EuclideanSpace.single i (1 : ℝ) ∈ unitSpherePlus n :=
          ⟨by rw [mem_unitSphere_iff]; simp,
           fun j ↦ by by_cases hj : j = i <;> simp [PiLp.single_apply, hj]⟩
        have hei_val : wrdG (l0EReal n) ρ x (EuclideanSpace.single i (1 : ℝ)) =
            ((score 0 : ℝ) : EReal) := by
          rw [wrdG_l0_eval, EuclideanSpace.l0Norm_single_of_ne_zero i (one_ne_zero : (1 : ℝ) ≠ 0),
            EuclideanSpace.inner_single_right]
          congr 1; simp only [starRingEnd_apply, star_trivial, one_mul, Nat.cast_one]
          dsimp [score]; rw [hxi0]; ring
        exact ⟨hei_mem, fun v hv ↦ hei_val.symm ▸ hminVal v hv⟩
      · exfalso
        rcases hKE' with h1 | h2
        · have h1' : K.Nonempty := h1; rw [hK0] at h1'; exact Finset.not_nonempty_empty h1'
        · have h2' : E.Nonempty := h2; rw [hE0] at h2'; exact Finset.not_nonempty_empty h2'

/-- Branch 1 of `\label{example:Haar}`: when `x 0 < √(2/ρ)`. -/
theorem isMinOn_wrdG_l0Norm_lt_iff [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x w : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (hlt : x 0 < Real.sqrt (2 / ρ)) :
    (w ∈ unitSpherePlus n ∧ IsMinOn (wrdG (l0EReal n) ρ x) (unitSpherePlus n) w) ↔
      ∃ i : Fin n, x i = x 0 ∧ w = EuclideanSpace.single i 1 := by
  classical
  have hK0 : Finset.univ.filter (fun i : Fin n ↦ Real.sqrt (2 / ρ) < x i) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro i _ h
    linarith [(hx.2 0 i (Fin.zero_le i)).trans_lt hlt]
  have hE0 : Finset.univ.filter (fun i : Fin n ↦ x i = Real.sqrt (2 / ρ)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro i _ h
    linarith [(hx.2 0 i (Fin.zero_le i)).trans_lt hlt]
  rw [isMinOn_wrdG_l0Norm_iff hρ hx]
  dsimp only; rw [hK0, hE0]; simp

/-- Branch 2 (repaired) of `\label{example:Haar}`: when `x 0 = √(2/ρ)` with prefix threshold `p`.
-/
theorem isMinOn_wrdG_l0Norm_eq_head_iff [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x w : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (heq : x 0 = Real.sqrt (2 / ρ)) (p : ℕ)
    (hp_eq : ∀ i : Fin n, i.val < p → x i = Real.sqrt (2 / ρ))
    (hp_lt : ∀ i : Fin n, p ≤ i.val → x i < Real.sqrt (2 / ρ)) :
    (w ∈ unitSpherePlus n ∧ IsMinOn (wrdG (l0EReal n) ρ x) (unitSpherePlus n) w) ↔
      ∃ S : Finset (Fin n), (∀ i ∈ S, i.val < p) ∧ S.Nonempty ∧
        w = (‖restrictVec x S‖)⁻¹ • restrictVec x S := by
  classical
  have hK0 : Finset.univ.filter (fun i : Fin n ↦ Real.sqrt (2 / ρ) < x i) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro i _ h
    linarith [(hx.2 0 i (Fin.zero_le i)).trans_eq heq]
  have hE_eq : Finset.univ.filter (fun i : Fin n ↦ x i = Real.sqrt (2 / ρ)) =
      Finset.univ.filter (fun i : Fin n ↦ i.val < p) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi ↦ by by_contra hge; exact (hp_lt i (not_lt.mp hge)).ne hi, fun hi ↦ hp_eq i hi⟩
  have hEne : (Finset.univ.filter (fun i : Fin n ↦ x i = Real.sqrt (2 / ρ))).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, heq⟩⟩
  rw [isMinOn_wrdG_l0Norm_iff hρ hx]
  dsimp only; rw [hK0, hE_eq]; rw [hE_eq] at hEne
  simp only [Finset.empty_union, Finset.not_nonempty_empty, hEne.ne_empty, false_or, true_and,
    hEne, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and, false_and]

/-- Branch 3 (repaired) of `\label{example:Haar}`: when `x_i > √(2/ρ)` for `i < k` (`1 ≤ k`)
and `x_i < √(2/ρ)` for `i ≥ k`. -/
theorem isMinOn_wrdG_l0Norm_gt_no_eq_iff [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x w : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (k : ℕ) (hk_pos : 0 < k)
    (hk_gt : ∀ i : Fin n, i.val < k → Real.sqrt (2 / ρ) < x i)
    (hk_lt : ∀ i : Fin n, k ≤ i.val → x i < Real.sqrt (2 / ρ)) :
    (w ∈ unitSpherePlus n ∧ IsMinOn (wrdG (l0EReal n) ρ x) (unitSpherePlus n) w) ↔
      w = (‖restrictVec x (Finset.univ.filter fun i : Fin n ↦ i.val < k)‖)⁻¹ •
        restrictVec x (Finset.univ.filter fun i : Fin n ↦ i.val < k) := by
  classical
  have hK_eq : Finset.univ.filter (fun i : Fin n ↦ Real.sqrt (2 / ρ) < x i) =
      Finset.univ.filter (fun i : Fin n ↦ i.val < k) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi ↦ by by_contra hge; exact not_lt_of_gt hi (hk_lt i (not_lt.mp hge)),
      fun hi ↦ hk_gt i hi⟩
  have hE0 : Finset.univ.filter (fun i : Fin n ↦ x i = Real.sqrt (2 / ρ)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro i _
    rcases lt_or_ge i.val k with hlt | hge
    · exact (hk_gt i hlt).ne'
    · exact (hk_lt i hge).ne
  have hKne : (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hk_pos⟩⟩
  rw [isMinOn_wrdG_l0Norm_iff hρ hx]
  dsimp only; rw [hK_eq, hE0]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, S, hSE, _, rfl⟩)
    · exfalso; obtain ⟨i, hi⟩ := hKne; rw [h1] at hi; exact Finset.notMem_empty i hi
    · rw [Finset.subset_empty.mp hSE, Finset.union_empty]
  · intro hw
    exact Or.inr ⟨Or.inl hKne, ∅, Finset.empty_subset _, by simpa using hKne, by simpa using hw⟩

/-- Branch 4 (repaired) of `\label{example:Haar}`: when `x_i > √(2/ρ)` for `i < k`,
`x_i = √(2/ρ)` for `k ≤ i < k + p`, and `x_i < √(2/ρ)` for `k + p ≤ i`. -/
theorem isMinOn_wrdG_l0Norm_gt_with_eq_iff [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x w : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (k p : ℕ) (hk_pos : 0 < k)
    (hk_gt : ∀ i : Fin n, i.val < k → Real.sqrt (2 / ρ) < x i)
    (hp_eq : ∀ i : Fin n, k ≤ i.val → i.val < k + p → x i = Real.sqrt (2 / ρ))
    (hkp_lt : ∀ i : Fin n, k + p ≤ i.val → x i < Real.sqrt (2 / ρ)) :
    (w ∈ unitSpherePlus n ∧ IsMinOn (wrdG (l0EReal n) ρ x) (unitSpherePlus n) w) ↔
      ∃ S : Finset (Fin n),
        (∀ i ∈ S, k ≤ i.val ∧ i.val < k + p) ∧
        w = (‖restrictVec x (Finset.univ.filter (fun i : Fin n ↦ i.val < k) ∪ S)‖)⁻¹ •
          restrictVec x (Finset.univ.filter (fun i : Fin n ↦ i.val < k) ∪ S) := by
  classical
  have hK_eq : Finset.univ.filter (fun i : Fin n ↦ Real.sqrt (2 / ρ) < x i) =
      Finset.univ.filter (fun i : Fin n ↦ i.val < k) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi; by_contra hge
      rcases lt_or_ge i.val (k + p) with hlt | hge'
      · exact hi.ne' (hp_eq i (not_lt.mp hge) hlt)
      · exact not_lt_of_gt hi (hkp_lt i hge')
    · intro hi; exact hk_gt i hi
  have hE_eq : Finset.univ.filter (fun i : Fin n ↦ x i = Real.sqrt (2 / ρ)) =
      Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val ∧ i.val < k + p) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hi ↦ ?_, fun ⟨h1, h2⟩ ↦ hp_eq i h1 h2⟩
    by_contra hnot
    rcases lt_or_ge i.val k with hlt | hge
    · exact (hk_gt i hlt).ne' hi
    · exact (hkp_lt i (by omega)).ne hi
  have hKne : (Finset.univ.filter (fun i : Fin n ↦ i.val < k)).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hk_pos⟩⟩
  rw [isMinOn_wrdG_l0Norm_iff hρ hx]
  dsimp only; rw [hK_eq, hE_eq]
  constructor
  · rintro (⟨hK0, _⟩ | ⟨_, S, hSE, _, hw⟩)
    · exfalso; obtain ⟨i, hi⟩ := hKne; rw [hK0] at hi; exact Finset.notMem_empty i hi
    · exact ⟨S, fun i hi ↦ (Finset.mem_filter.mp (hSE hi)).2, hw⟩
  · rintro ⟨S, hS, hw⟩
    exact Or.inr ⟨Or.inl hKne, S, fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hS i hi⟩,
      ⟨0, Finset.mem_union_left S (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hk_pos⟩)⟩, hw⟩

/-- WRD $d$-step energy difference for `l0EReal n`: `0` at `x = 0`, `1 - ρ / 2 * (x 0) ^ 2` when
`x ≠ 0` and `x 0 ≤ √(2/ρ)`, and `∑ i ∈ K, (1 - ρ / 2 * (x i) ^ 2)` when `√(2/ρ) < x 0`. -/
theorem wrdF_l0Norm_dStep_diff [NeZero n] {ρ : ℝ} (hρ : 0 < ρ)
    {x wStar : EuclideanSpace ℝ (Fin n)} (hx : x ∈ monotoneCone n)
    (hwStar : wStar ∈ unitSpherePlus n)
    (hmin : IsMinOn (wrdG (l0EReal n) ρ x) (unitSpherePlus n) wStar) :
    wrdF (l0EReal n) ρ x (⟪x, wStar⟫_ℝ • wStar) - wrdF (l0EReal n) ρ x 0 =
      if x = 0 then 0
      else if x 0 ≤ Real.sqrt (2 / ρ) then
        ((1 - ρ / 2 * (x 0) ^ 2 : ℝ) : EReal)
      else
        ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ Real.sqrt (2 / ρ) < x i),
          (1 - ρ / 2 * (x i) ^ 2) : ℝ) : EReal) := by
  classical
  have hF0 : wrdF (l0EReal n) ρ x 0 = ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
    rw [wrdF_def, l0EReal_def, zero_sub, norm_neg, EuclideanSpace.l0Norm_zero, Nat.cast_zero,
      add_zero]
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [wrdF_def, l0EReal_def]
  · rw [ite_eq_right hx0]
    have hpos : 0 < ⟪x, wStar⟫_ℝ :=
      inner_pos_of_isMinOn_wrdG (isSignedPermInvariant_l0EReal n)
        (fun _ ↦ EReal.coe_ne_bot _) hρ hx hx0 hwStar hmin (EReal.coe_ne_top _)
    have hF_eq : wrdF (l0EReal n) ρ x (⟪x, wStar⟫_ℝ • wStar) =
        ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) + wrdG (l0EReal n) ρ x wStar := by
      rw [wrdF_smul_eq_wrdG (isScaleInvariant_l0EReal n) ρ x hwStar.1 hpos, sub_self,
        zero_pow two_ne_zero, mul_zero, zero_add]
    have hG_val : wrdG (l0EReal n) ρ x wStar =
        if x 0 ≤ Real.sqrt (2 / ρ) then ((1 - ρ / 2 * (x 0) ^ 2 : ℝ) : EReal)
        else ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ Real.sqrt (2 / ρ) < x i),
          (1 - ρ / 2 * (x i) ^ 2) : ℝ) : EReal) := by
      rcases (isMinOn_wrdG_l0Norm_iff hρ hx).mp ⟨hwStar, hmin⟩ with
        ⟨hK0, _, i, hxi0, rfl⟩ | ⟨hKE, S, hSE, hKSne, hw_eq⟩
      · have hxle : x 0 ≤ Real.sqrt (2 / ρ) := by
          by_contra hgt; push Not at hgt
          have h0K : (0 : Fin n) ∈ Finset.univ.filter (fun i : Fin n ↦ Real.sqrt (2 / ρ) < x i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hgt⟩
          rw [hK0] at h0K; exact Finset.notMem_empty 0 h0K
        rw [ite_eq_left hxle, wrdG_l0_eval,
          EuclideanSpace.l0Norm_single_of_ne_zero i (one_ne_zero : (1 : ℝ) ≠ 0),
          EuclideanSpace.inner_single_right]
        congr 1; simp only [starRingEnd_apply, star_trivial, one_mul, Nat.cast_one]
        rw [hxi0]; ring
      · have hpos_KS : ∀ i ∈ Finset.univ.filter (fun i : Fin n ↦ Real.sqrt (2 / ρ) < x i) ∪ S,
            0 < x i := fun i hi ↦ by
          have hc_pos : 0 < Real.sqrt (2 / ρ) := Real.sqrt_pos.mpr (div_pos two_pos hρ)
          rcases Finset.mem_union.mp hi with hiK | hiS
          · exact hc_pos.trans (Finset.mem_filter.mp hiK).2
          · exact (Finset.mem_filter.mp (hSE hiS)).2 ▸ hc_pos
        rw [hw_eq, wrdG_l0_eval, wrdG_l0_restrictVec hpos_KS hKSne]
        have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n ↦ Real.sqrt (2 / ρ) < x i)) S :=
          Finset.disjoint_left.mpr fun i h1 h2 ↦
            (Finset.mem_filter.mp h1).2.ne' (Finset.mem_filter.mp (hSE h2)).2
        have hS0 : ∑ i ∈ S, (1 - ρ / 2 * (x i) ^ 2) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hxi := (Finset.mem_filter.mp (hSE hi)).2
            have hsq : (x i) ^ 2 = 2 / ρ := by rw [hxi, Real.sq_sqrt (div_pos two_pos hρ).le]
            rw [hsq]; field_simp [hρ.ne']; ring
        rw [Finset.sum_union hdisj, hS0, add_zero]
        by_cases hxle : x 0 ≤ Real.sqrt (2 / ρ)
        · rw [ite_eq_left hxle]
          have hK0 : Finset.univ.filter (fun i : Fin n ↦ Real.sqrt (2 / ρ) < x i) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro i _ h
            linarith [(hx.2 0 i (Fin.zero_le i)).trans hxle]
          have hEne : (Finset.univ.filter (fun i : Fin n ↦ x i = Real.sqrt (2 / ρ))).Nonempty := by
            rcases hKE with hK | hE
            · rw [hK0] at hK; exact absurd hK Finset.not_nonempty_empty
            · exact hE
          obtain ⟨i, hi⟩ := hEne
          have hxi : x i = Real.sqrt (2 / ρ) := (Finset.mem_filter.mp hi).2
          have hx0_eq : x 0 = Real.sqrt (2 / ρ) :=
            le_antisymm hxle (hxi ▸ hx.2 0 i (Fin.zero_le i))
          have hsq0 : (x 0) ^ 2 = 2 / ρ := by rw [hx0_eq, Real.sq_sqrt (div_pos two_pos hρ).le]
          rw [hK0, Finset.sum_empty]; congr 1; rw [hsq0]; field_simp [hρ.ne']; ring
        · rw [ite_eq_right hxle]
    rw [hF_eq, hF0, hG_val]
    split_ifs <;> · rw [← EReal.coe_add, ← EReal.coe_sub]; congr 1; ring

end L0Example

end Papers.arxiv_2404_00713
