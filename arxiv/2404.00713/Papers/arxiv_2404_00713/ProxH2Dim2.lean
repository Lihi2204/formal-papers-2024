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

public import Papers.arxiv_2404_00713.Basic
public import Papers.arxiv_2404_00713.SphereQuadratic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Proximity Operator of $h_2$: Matrix Formulation, Constant Vectors, and Dimension Two

This module formalizes the quadratic WRD reformulation (`\eqref{def:A2}`), the positive constant
vector theorem, the two-dimensional closed-form analysis, and the Regions I, II, III comparison
between $h_2$ and $\|\cdot\|_0$ from Section 3.1 of *Computing Proximity Operators of Scale and
Signed
Permutation Invariant Functions* (`arXiv:2404.00713v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_00713.onesVecH2`, `Papers.arxiv_2404_00713.A2`,
  `Papers.arxiv_2404_00713.A2_isHermitian`, `Papers.arxiv_2404_00713.A2_mulVec_eq`,
  `Papers.arxiv_2404_00713.wrdG_h2_eq_sphereQuadObj`:
  the all-ones vector $\ve$, the symmetric rank-2 update matrix $\mA_{\rho,\vx}$, and the equality
  between the WRD $\vw$-step objective $G$ for $h_2$ and `sphereQuadObj (A2 ρ x) 0` on
  `unitSpherePlus n`.
- `Papers.arxiv_2404_00713.proxOp_h2_zero`,
  `Papers.arxiv_2404_00713.mem_proxOp_h2_smul_onesVecH2_of_gt`,
  `Papers.arxiv_2404_00713.mem_proxOp_h2_smul_onesVecH2_of_eq`,
  `Papers.arxiv_2404_00713.mem_proxOp_h2_smul_onesVecH2_of_lt`,
  `Papers.arxiv_2404_00713.proxOp_h2_smul_onesVecH2_eq`:
  exact proximity operator of $h_2$ at the origin and at positive multiples of $\ve$.
- `Papers.arxiv_2404_00713.thetaStarH2`, `Papers.arxiv_2404_00713.wStarH2`,
  `Papers.arxiv_2404_00713.isMinOn_wrdG_h2_finTwo`,
  `Papers.arxiv_2404_00713.isUniqueMinOn_wrdG_h2_finTwo`,
  `Papers.arxiv_2404_00713.mem_proxOp_h2_finTwo_iff`:
  closed-form angle $\theta^\star$, unique unit-sphere minimizer $\vw^\star$, and four-branch
  proximity operator of $h_2$ on $\mathbb{R}^2_\downarrow \setminus \{\alpha \ve\}$.
- `Papers.arxiv_2404_00713.regionIL0`, `Papers.arxiv_2404_00713.regionIIL0`,
  `Papers.arxiv_2404_00713.regionIIIL0`, `Papers.arxiv_2404_00713.regionIH2`,
  `Papers.arxiv_2404_00713.regionIIH2`, `Papers.arxiv_2404_00713.regionIIIH2`:
  partitions of $\mathbb{R}^2_\downarrow$ and $\mathbb{R}^2_\downarrow \setminus \{\alpha \ve\}$
  with explicit proximity characterizations on each region and on the diagonal line $x_1 = x_2$.

## Source correspondence

Corresponds to Section 3 (`\label{sec:h2}`, lines 559–687) of
`MP_Main.tex`.

## Formalization Notes

None in the definitions and results of this file.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_00713

/-! ### 1. The all-ones vector $\ve$, matrix $A_{\rho, x}$, and WRD reduction (`\eqref{def:A2}`) -/

section MatrixAndWRD

variable {n : ℕ}

/-- The all-ones vector $\ve \in \mathbb{R}^n$. -/
def onesVecH2 (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun _ : Fin n ↦ 1)

lemma onesVecH2_def (n : ℕ) : onesVecH2 n = WithLp.toLp 2 (fun _ : Fin n ↦ 1) := rfl

@[simp, grind =] lemma onesVecH2_apply (n : ℕ) (i : Fin n) : onesVecH2 n i = 1 := rfl

lemma onesVecH2_mem_nonnegOrthant (n : ℕ) : onesVecH2 n ∈ nonnegOrthant n :=
  fun _ ↦ zero_le_one

lemma onesVecH2_mem_monotoneCone (n : ℕ) : onesVecH2 n ∈ monotoneCone n :=
  ⟨onesVecH2_mem_nonnegOrthant n, fun _ _ _ ↦ le_rfl⟩

lemma onesVecH2_ne_zero [NeZero n] : onesVecH2 n ≠ 0 := by
  intro h0
  have h : onesVecH2 n 0 = (0 : EuclideanSpace ℝ (Fin n)) 0 := by rw [h0]
  simp at h

@[grind =] lemma norm_sq_onesVecH2 (n : ℕ) : ‖onesVecH2 n‖ ^ 2 = n := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [onesVecH2_apply]

@[simp, grind =] lemma norm_onesVecH2 (n : ℕ) : ‖onesVecH2 n‖ = Real.sqrt n := by
  rw [← Real.sqrt_sq (norm_nonneg (onesVecH2 n)), norm_sq_onesVecH2]

@[simp, grind =] lemma l1Norm_onesVecH2 (n : ℕ) : EuclideanSpace.l1Norm (onesVecH2 n) = n := by
  rw [EuclideanSpace.l1Norm_def]
  simp [onesVecH2_apply]

@[simp, grind =] lemma inner_onesVecH2_right (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, onesVecH2 n⟫_ℝ = ∑ i : Fin n, x i := by
  rw [PiLp.inner_apply]
  simp [onesVecH2_apply]

@[simp, grind =] lemma inner_onesVecH2_left (x : EuclideanSpace ℝ (Fin n)) :
    ⟪onesVecH2 n, x⟫_ℝ = ∑ i : Fin n, x i := by
  rw [real_inner_comm, inner_onesVecH2_right]

lemma l1Norm_eq_sum_of_nonneg {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegOrthant n) :
    EuclideanSpace.l1Norm x = ∑ i : Fin n, x i := by
  rw [EuclideanSpace.l1Norm_def]
  exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx i)

lemma l1Norm_eq_inner_onesVecH2 {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegOrthant n) :
    EuclideanSpace.l1Norm x = ⟪x, onesVecH2 n⟫_ℝ := by
  rw [inner_onesVecH2_right, l1Norm_eq_sum_of_nonneg hx]

lemma sum_sq_sub_mean_eq {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegOrthant n) :
    ∑ i : Fin n, (x i - EuclideanSpace.l1Norm x / n) ^ 2 =
      ‖x‖ ^ 2 - (EuclideanSpace.l1Norm x) ^ 2 / n := by
  by_cases hn : n = 0
  · subst hn; simp [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.l1Norm_def]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hsum : ∑ i : Fin n, x i = EuclideanSpace.l1Norm x := (l1Norm_eq_sum_of_nonneg hx).symm
    have hexp : ∑ i : Fin n, (x i - EuclideanSpace.l1Norm x / n) ^ 2 =
        (∑ i : Fin n, x i ^ 2) - 2 * (EuclideanSpace.l1Norm x / n) * (∑ i : Fin n, x i) +
          n * (EuclideanSpace.l1Norm x / n) ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmid : ∑ i : Fin n, 2 * x i * (EuclideanSpace.l1Norm x / n) =
          2 * (EuclideanSpace.l1Norm x / n) * ∑ i : Fin n, x i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hmid]
    rw [hexp, hsum, EuclideanSpace.real_norm_sq_eq]
    field_simp [hn_ne]
    ring

lemma l1Norm_eq_sqrt_card_mul_norm_iff {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ nonnegOrthant n) :
    EuclideanSpace.l1Norm x = Real.sqrt n * ‖x‖ ↔ ∃ α : ℝ, x = α • onesVecH2 n := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨fun _ ↦ ⟨0, by ext i; exact Fin.elim0 i⟩, fun _ ↦ ?_⟩
    simp [EuclideanSpace.l1Norm_def]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    constructor
    · intro heq
      have hsq : (EuclideanSpace.l1Norm x) ^ 2 = n * ‖x‖ ^ 2 := by
        calc (EuclideanSpace.l1Norm x) ^ 2 = (Real.sqrt n * ‖x‖) ^ 2 := by rw [heq]
          _ = Real.sqrt n ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ _
          _ = n * ‖x‖ ^ 2 := by rw [Real.sq_sqrt hn_pos.le]
      have hdiff0 : ‖x‖ ^ 2 - (EuclideanSpace.l1Norm x) ^ 2 / n = 0 := by
        rw [hsq]; field_simp [hn_pos.ne']; ring
      have hsum0 : ∑ i : Fin n, (x i - EuclideanSpace.l1Norm x / n) ^ 2 = 0 := by
        rw [sum_sq_sub_mean_eq hx, hdiff0]
      refine ⟨EuclideanSpace.l1Norm x / n, ?_⟩
      ext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum0 i
        (Finset.mem_univ i)
      simp only [PiLp.smul_apply, smul_eq_mul, onesVecH2_apply, mul_one]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
    · rintro ⟨α, rfl⟩
      have hα : 0 ≤ α := by
        have hi := hx ⟨0, Nat.pos_of_ne_zero hn⟩
        simpa [onesVecH2_apply] using hi
      rw [EuclideanSpace.l1Norm_smul, norm_smul, Real.norm_of_nonneg hα, abs_of_nonneg hα,
        l1Norm_onesVecH2, norm_onesVecH2]
      have hsq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
      nth_rw 1 [hsq]
      ring

lemma l1Norm_lt_sqrt_card_mul_norm_of_not_smul {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) :
    EuclideanSpace.l1Norm x < Real.sqrt n * ‖x‖ := by
  have hle : EuclideanSpace.l1Norm x ≤ Real.sqrt n * ‖x‖ := by
    simpa using EuclideanSpace.l1Norm_le_sqrt_card_mul_norm x
  exact lt_of_le_of_ne hle fun h ↦ hnot ((l1Norm_eq_sqrt_card_mul_norm_iff hx).mp h)

lemma l1Norm_sq_lt_card_mul_norm_sq_of_not_smul {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) :
    EuclideanSpace.l1Norm x ^ 2 < n * ‖x‖ ^ 2 := by
  have hlt := l1Norm_lt_sqrt_card_mul_norm_of_not_smul hx hnot
  have hsq : EuclideanSpace.l1Norm x ^ 2 < (Real.sqrt n * ‖x‖) ^ 2 :=
    sq_lt_sq' (by linarith [EuclideanSpace.l1Norm_nonneg x, Real.sqrt_nonneg n, norm_nonneg x]) hlt
  rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq

lemma ne_zero_of_not_smul_onesVecH2 {x : EuclideanSpace ℝ (Fin n)}
    (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) : x ≠ 0 :=
  fun h0 ↦ hnot ⟨0, by rw [h0, zero_smul]⟩

lemma l1Norm_pos_of_not_smul_onesVecH2 {x : EuclideanSpace ℝ (Fin n)}
    (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) :
    0 < EuclideanSpace.l1Norm x :=
  lt_of_le_of_ne (EuclideanSpace.l1Norm_nonneg x) (Ne.symm fun h0 ↦
    ne_zero_of_not_smul_onesVecH2 hnot ((EuclideanSpace.l1Norm_eq_zero_iff x).mp h0))

lemma two_le_card_of_not_smul_onesVecH2 {x : EuclideanSpace ℝ (Fin n)}
    (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) : 2 ≤ n := by
  by_contra hlt
  have hle : n ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
  · exact hnot ⟨0, by ext i; exact Fin.elim0 i⟩
  · exact hnot ⟨x 0, by ext i; fin_cases i; simp⟩

lemma head_gt_last_of_not_smul_onesVecH2 [NeZero n] {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ monotoneCone n) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 n) :
    x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ < x 0 := by
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  have hle : x lastIdx ≤ x 0 := hx.2 0 lastIdx (Fin.zero_le lastIdx)
  refine lt_of_le_of_ne hle fun heq ↦ hnot ⟨x 0, ?_⟩
  ext i
  have h1 : x i ≤ x 0 := hx.2 0 i (Fin.zero_le i)
  have h2 : x lastIdx ≤ x i := hx.2 i lastIdx (by
    change i.val ≤ n - 1
    omega)
  simp only [PiLp.smul_apply, smul_eq_mul, onesVecH2_apply, mul_one]
  linarith

/-- The symmetric matrix $\mA_{\rho,\vx} = 2\ve\ve^\top - \rho\vx\vx^\top$ for $h_2$. -/
def A2 (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ 2 - ρ * x i * x j

lemma A2_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    A2 ρ x = Matrix.of fun i j ↦ 2 - ρ * x i * x j := rfl

@[simp, grind =] lemma A2_apply (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    A2 ρ x i j = 2 - ρ * x i * x j := rfl

lemma A2_isHermitian (ρ : ℝ) (x : EuclideanSpace ℝ (Fin n)) : (A2 ρ x).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, A2_apply]
  ring

lemma A2_mulVec_eq (ρ : ℝ) (x u : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 ((A2 ρ x).mulVec (WithLp.ofLp u)) =
      (2 * ⟪onesVecH2 n, u⟫_ℝ) • onesVecH2 n - (ρ * ⟪x, u⟫_ℝ) • x := by
  ext i
  simp only [Matrix.mulVec, dotProduct, A2_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    onesVecH2_apply, mul_one, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hsplit : ∑ j : Fin n, (2 - ρ * x i * x j) * u j =
      2 * (∑ j : Fin n, u j) - ρ * (∑ j : Fin n, u j * x j) * x i := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    congr 1
    · rw [← Finset.mul_sum]
    · rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  exact hsplit

lemma dotProduct_A2_mulVec (ρ : ℝ) (x w : EuclideanSpace ℝ (Fin n)) :
    dotProduct (WithLp.ofLp w) ((A2 ρ x).mulVec (WithLp.ofLp w)) =
      2 * (∑ i : Fin n, w i) ^ 2 - ρ * ⟪x, w⟫_ℝ ^ 2 := by
  have hinner : dotProduct (WithLp.ofLp w) ((A2 ρ x).mulVec (WithLp.ofLp w)) =
      ⟪w, WithLp.toLp 2 ((A2 ρ x).mulVec (WithLp.ofLp w))⟫_ℝ := by
    rw [PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change w i * ((A2 ρ x).mulVec (WithLp.ofLp w) i) =
      ((A2 ρ x).mulVec (WithLp.ofLp w) i) * w i
    ring
  rw [hinner, A2_mulVec_eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    inner_onesVecH2_left, inner_onesVecH2_right, real_inner_comm w x]
  ring

lemma sphereQuadObj_A2_eq (ρ : ℝ) (x w : EuclideanSpace ℝ (Fin n)) :
    sphereQuadObj (A2 ρ x) 0 w = (∑ i : Fin n, w i) ^ 2 - (ρ / 2) * ⟪x, w⟫_ℝ ^ 2 := by
  rw [sphereQuadObj_zero_linear, dotProduct_A2_mulVec]
  ring

lemma wrdG_h2_eq_sphereQuadObj {ρ : ℝ} {x w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ unitSpherePlus n) :
    wrdG (hpEReal 2) ρ x w = ((sphereQuadObj (A2 ρ x) 0 w : ℝ) : EReal) := by
  have hw0 : w ≠ 0 := fun h0 ↦ by
    have h1 := hw.1; rw [mem_unitSphere_iff, h0, norm_zero] at h1; norm_num at h1
  rw [wrdG_def, hpEReal_def, hpFun_ne_zero 2 hw0, mem_unitSphere_iff.mp hw.1, div_one,
    ← EReal.coe_add, sphereQuadObj_A2_eq, l1Norm_eq_sum_of_nonneg hw.2]
  congr 1; ring

lemma wrdG_h2_dStep_lt_iff {ρ : ℝ} {x w : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ nonnegOrthant n) (hw : w ∈ unitSpherePlus n) :
    wrdF (hpEReal 2) ρ x (⟪x, w⟫_ℝ • w) < wrdF (hpEReal 2) ρ x 0 ↔
      wrdG (hpEReal 2) ρ x w < 0 := by
  have hF0 : wrdF (hpEReal 2) ρ x 0 = ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
    rw [wrdF_def, hpEReal_def, hpFun_zero, EReal.coe_zero, add_zero, zero_sub, norm_neg]
  have hinner_nn : 0 ≤ ⟪x, w⟫_ℝ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw.2 i) (hx i)
  rcases eq_or_lt_of_le hinner_nn with h0 | hpos
  · have h0' : ⟪x, w⟫_ℝ = 0 := h0.symm
    rw [h0', zero_smul, lt_self_iff_false, false_iff, wrdG_h2_eq_sphereQuadObj hw]
    change ¬ ((sphereQuadObj (A2 ρ x) 0 w : ℝ) : EReal) < ((0 : ℝ) : EReal)
    rw [EReal.coe_lt_coe_iff, sphereQuadObj_A2_eq, h0']
    have h1 : 1 ≤ ∑ i : Fin n, w i := by
      rw [← l1Norm_eq_sum_of_nonneg hw.2]
      exact EuclideanSpace.one_le_l1Norm_of_norm_eq_one hw.1
    nlinarith
  · rw [wrdF_smul_eq_wrdG (isScaleInvariant_hpEReal 2 n) ρ x hw.1 hpos, sub_self,
      zero_pow two_ne_zero, mul_zero, zero_add, hF0, wrdG_h2_eq_sphereQuadObj hw,
      ← EReal.coe_add, EReal.coe_lt_coe_iff]
    change _ ↔ ((sphereQuadObj (A2 ρ x) 0 w : ℝ) : EReal) < ((0 : ℝ) : EReal)
    rw [EReal.coe_lt_coe_iff]
    constructor <;> intro h <;> linarith

lemma wrdG_h2_dStep_eq_iff {ρ : ℝ} {x w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ unitSpherePlus n) (hpos : 0 < ⟪x, w⟫_ℝ) :
    wrdF (hpEReal 2) ρ x (⟪x, w⟫_ℝ • w) = wrdF (hpEReal 2) ρ x 0 ↔
      wrdG (hpEReal 2) ρ x w = 0 := by
  have hF0 : wrdF (hpEReal 2) ρ x 0 = ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
    rw [wrdF_def, hpEReal_def, hpFun_zero, EReal.coe_zero, add_zero, zero_sub, norm_neg]
  rw [wrdF_smul_eq_wrdG (isScaleInvariant_hpEReal 2 n) ρ x hw.1 hpos, sub_self,
    zero_pow two_ne_zero, mul_zero, zero_add, hF0, wrdG_h2_eq_sphereQuadObj hw,
    ← EReal.coe_add, EReal.coe_eq_coe_iff]
  change _ ↔ ((sphereQuadObj (A2 ρ x) 0 w : ℝ) : EReal) = ((0 : ℝ) : EReal)
  rw [EReal.coe_eq_coe_iff]
  constructor <;> intro h <;> linarith

lemma wrdG_h2_dStep_gt_iff {ρ : ℝ} {x w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ unitSpherePlus n) (hpos : 0 < ⟪x, w⟫_ℝ) :
    wrdF (hpEReal 2) ρ x 0 < wrdF (hpEReal 2) ρ x (⟪x, w⟫_ℝ • w) ↔
      0 < wrdG (hpEReal 2) ρ x w := by
  have hF0 : wrdF (hpEReal 2) ρ x 0 = ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
    rw [wrdF_def, hpEReal_def, hpFun_zero, EReal.coe_zero, add_zero, zero_sub, norm_neg]
  rw [wrdF_smul_eq_wrdG (isScaleInvariant_hpEReal 2 n) ρ x hw.1 hpos, sub_self,
    zero_pow two_ne_zero, mul_zero, zero_add, hF0, wrdG_h2_eq_sphereQuadObj hw,
    ← EReal.coe_add, EReal.coe_lt_coe_iff]
  change _ ↔ ((0 : ℝ) : EReal) < ((sphereQuadObj (A2 ρ x) 0 w : ℝ) : EReal)
  rw [EReal.coe_lt_coe_iff]
  constructor <;> intro h <;> linarith

end MatrixAndWRD

/-! ### 2. Proximity operator at the origin and at positive multiples of $\ve$
(`thm:positive-multiple-1`) -/

section OriginAndConstantVectors

variable {n : ℕ}

/-- At the origin $x = 0$, the proximity operator of $h_2$ is `{0}`. -/
theorem proxOp_h2_zero {ρ : ℝ} (hρ : 0 < ρ) :
    proxOp (hpEReal 2) (1 / ρ) (0 : EuclideanSpace ℝ (Fin n)) = {0} := by
  ext u
  rw [mem_proxOp_inv_iff hρ, isMinOn_univ_iff, Set.mem_singleton_iff]
  constructor
  · intro hmin
    by_contra hu0
    have h0 := hmin 0
    simp only [sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero, EReal.coe_zero, zero_add,
      hpEReal_def, hpFun_zero, ← EReal.coe_add] at h0
    change ((ρ / 2 * ‖u‖ ^ 2 + hpFun 2 u : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) at h0
    rw [EReal.coe_le_coe_iff] at h0
    have hpos_quad : 0 < ρ / 2 * ‖u‖ ^ 2 :=
      mul_pos (half_pos hρ) (sq_pos_of_pos (norm_pos_iff.mpr hu0))
    have hpos_hp : 1 ≤ hpFun 2 u := one_le_hpFun_of_ne_zero 2 hu0
    linarith
  · rintro rfl v
    simp only [sub_zero, norm_zero, zero_pow two_ne_zero, mul_zero, EReal.coe_zero, zero_add,
      hpEReal_def, hpFun_zero, ← EReal.coe_add]
    change ((0 : ℝ) : EReal) ≤ ((ρ / 2 * ‖v‖ ^ 2 + hpFun 2 v : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff]
    exact add_nonneg (mul_nonneg (half_pos hρ).le (sq_nonneg _)) (hpFun_nonneg 2 v)

lemma wrdG_h2_smul_onesVecH2 (ρ α : ℝ) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ unitSpherePlus n) :
    wrdG (hpEReal 2) ρ (α • onesVecH2 n) w =
      (((1 / 2 : ℝ) * (2 - ρ * α ^ 2) * EuclideanSpace.l1Norm w ^ 2 : ℝ) : EReal) := by
  rw [wrdG_h2_eq_sphereQuadObj hw, sphereQuadObj_A2_eq, real_inner_smul_left,
    inner_onesVecH2_left, l1Norm_eq_sum_of_nonneg hw.2]
  congr 1; ring

/-- First branch of the positive constant-vector characterization: if `2 < ρ * α ^ 2`, then
`proxOp (hpEReal 2) (1 / ρ) (α • onesVecH2 n) = {α • onesVecH2 n}`. -/
theorem mem_proxOp_h2_smul_onesVecH2_of_gt [NeZero n] {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (hgt : 2 < ρ * α ^ 2) (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ proxOp (hpEReal 2) (1 / ρ) (α • onesVecH2 n) ↔ u = α • onesVecH2 n := by
  let x : EuclideanSpace ℝ (Fin n) := α • onesVecH2 n
  have hx_mono : x ∈ monotoneCone n := smul_mem_monotoneCone hα.le (onesVecH2_mem_monotoneCone n)
  have hx_pos : ∀ i : Fin n, 0 < x i := fun i ↦ by simpa [x, onesVecH2_apply] using hα
  let wStar : EuclideanSpace ℝ (Fin n) := (Real.sqrt n)⁻¹ • onesVecH2 n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsqn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hwStar_mem : wStar ∈ unitSpherePlus n := by
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [mem_unitSphere_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqn_pos.le),
        norm_onesVecH2, inv_mul_cancel₀ hsqn_pos.ne']
    · simp only [wStar, PiLp.smul_apply, smul_eq_mul, onesVecH2_apply, mul_one]
      exact inv_nonneg.mpr hsqn_pos.le
  have hl1_wStar : EuclideanSpace.l1Norm wStar = Real.sqrt n := by
    rw [EuclideanSpace.l1Norm_smul, abs_of_pos (inv_pos.mpr hsqn_pos), l1Norm_onesVecH2]
    calc (Real.sqrt n)⁻¹ * n = (Real.sqrt n)⁻¹ * (Real.sqrt n * Real.sqrt n) := by
          rw [Real.mul_self_sqrt hn_pos.le]
      _ = Real.sqrt n := by field_simp [hsqn_pos.ne']
  have hmin_wStar : IsMinOn (wrdG (hpEReal 2) ρ x) (unitSpherePlus n) wStar := by
    intro w hw
    change wrdG (hpEReal 2) ρ x wStar ≤ wrdG (hpEReal 2) ρ x w
    rw [wrdG_h2_smul_onesVecH2 ρ α hwStar_mem, wrdG_h2_smul_onesVecH2 ρ α hw, EReal.coe_le_coe_iff,
      hl1_wStar, Real.sq_sqrt hn_pos.le]
    have hl1_le : EuclideanSpace.l1Norm w ^ 2 ≤ n := by
      have h1 : EuclideanSpace.l1Norm w ≤ Real.sqrt n := by
        simpa [mem_unitSphere_iff.mp hw.1] using EuclideanSpace.l1Norm_le_sqrt_card_mul_norm w
      have hsq : EuclideanSpace.l1Norm w ^ 2 ≤ (Real.sqrt n) ^ 2 :=
        sq_le_sq' (by linarith [EuclideanSpace.l1Norm_nonneg w, hsqn_pos]) h1
      rwa [Real.sq_sqrt hn_pos.le] at hsq
    nlinarith
  have hF_lt : wrdF (hpEReal 2) ρ x (⟪x, wStar⟫_ℝ • wStar) < wrdF (hpEReal 2) ρ x 0 := by
    rw [wrdG_h2_dStep_lt_iff (monotoneCone_subset_nonnegOrthant n hx_mono) hwStar_mem,
      wrdG_h2_smul_onesVecH2 ρ α hwStar_mem, hl1_wStar, Real.sq_sqrt hn_pos.le]
    change (((1 / 2 : ℝ) * (2 - ρ * α ^ 2) * n : ℝ) : EReal) < ((0 : ℝ) : EReal)
    rw [EReal.coe_lt_coe_iff]
    nlinarith
  have htarget_eq : ⟪x, wStar⟫_ℝ • wStar = x := by
    rw [real_inner_smul_left, real_inner_smul_right, inner_onesVecH2_left, smul_smul]
    have hsum1 : ∑ i : Fin n, (onesVecH2 n) i = n := by simp [onesVecH2_apply]
    have hcoeff : α * ((Real.sqrt n)⁻¹ * n) * (Real.sqrt n)⁻¹ = α := by
      have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn_pos.le
      field_simp [hsqn_pos.ne']
      nlinarith
    rw [hsum1, hcoeff]
  rw [mem_proxOp_iff_wrd_of_pos (isScaleInvariant_hpEReal 2 n) (isSignedPermInvariant_hpEReal 2 n)
    (isProperLsc_hpEReal 2 n) hρ hx_mono hx_pos hwStar_mem hmin_wStar]
  constructor
  · rintro (⟨rfl, hle⟩ | ⟨w', hw', hw'_min, _, rfl⟩)
    · exfalso; exact absurd hle (not_le_of_gt hF_lt)
    · have hl1_eq : EuclideanSpace.l1Norm w' ^ 2 = n := by
        have hG : wrdG (hpEReal 2) ρ x w' = wrdG (hpEReal 2) ρ x wStar :=
          le_antisymm (hw'_min hwStar_mem) (hmin_wStar hw')
        rw [wrdG_h2_smul_onesVecH2 ρ α hw', wrdG_h2_smul_onesVecH2 ρ α hwStar_mem,
          EReal.coe_eq_coe_iff, hl1_wStar, Real.sq_sqrt hn_pos.le] at hG
        have hne : (1 / 2 : ℝ) * (2 - ρ * α ^ 2) ≠ 0 := by linarith
        exact mul_left_cancel₀ hne hG
      have hl1_sqrt : EuclideanSpace.l1Norm w' = Real.sqrt n := by
        rw [← Real.sqrt_sq (EuclideanSpace.l1Norm_nonneg w'), hl1_eq]
      have hsmul : ∃ β : ℝ, w' = β • onesVecH2 n :=
        (l1Norm_eq_sqrt_card_mul_norm_iff hw'.2).mp
          (by simpa [mem_unitSphere_iff.mp hw'.1] using hl1_sqrt)
      obtain ⟨β, rfl⟩ := hsmul
      have hβ_pos : 0 < β := by
        have h0 : 0 ≤ (β • onesVecH2 n) 0 := hw'.2 0
        have hne : β ≠ 0 := by
          rintro rfl
          have h1 := hw'.1; rw [zero_smul, mem_unitSphere_iff, norm_zero] at h1; norm_num at h1
        simp only [PiLp.smul_apply, smul_eq_mul, onesVecH2_apply, mul_one] at h0
        exact lt_of_le_of_ne h0 hne.symm
      have hβ_eq : β = (Real.sqrt n)⁻¹ := by
        have hnorm := mem_unitSphere_iff.mp hw'.1
        rw [norm_smul, Real.norm_of_nonneg hβ_pos.le, norm_onesVecH2] at hnorm
        exact eq_inv_of_mul_eq_one_left hnorm
      rw [hβ_eq]
      exact htarget_eq
  · rintro rfl
    exact Or.inr ⟨wStar, hwStar_mem, hmin_wStar, hF_lt.le, htarget_eq.symm⟩

/-- Second branch of the positive constant-vector characterization: if `ρ * α ^ 2 = 2`, then
`proxOp (hpEReal 2) (1 / ρ) (α • onesVecH2 n)` is `{0} ∪ {(α * ‖w‖₁) • w | w ∈ unitSpherePlus n}`.
-/
theorem mem_proxOp_h2_smul_onesVecH2_of_eq [NeZero n] {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (heq : ρ * α ^ 2 = 2) (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ proxOp (hpEReal 2) (1 / ρ) (α • onesVecH2 n) ↔
      u = 0 ∨ ∃ w ∈ unitSpherePlus n, u = (α * EuclideanSpace.l1Norm w) • w := by
  let x : EuclideanSpace ℝ (Fin n) := α • onesVecH2 n
  have hx_mono : x ∈ monotoneCone n := smul_mem_monotoneCone hα.le (onesVecH2_mem_monotoneCone n)
  have hx_pos : ∀ i : Fin n, 0 < x i := fun i ↦ by simpa [x, onesVecH2_apply] using hα
  let w₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have hw₀_mem : w₀ ∈ unitSpherePlus n :=
    ⟨by simp [w₀], fun i ↦ by by_cases hi : i = 0 <;> simp [w₀, PiLp.single_apply, hi]⟩
  have hG_zero : ∀ w ∈ unitSpherePlus n, wrdG (hpEReal 2) ρ x w = 0 := fun w hw ↦ by
    rw [wrdG_h2_smul_onesVecH2 ρ α hw, heq]
    simp
  have hmin_all : ∀ w ∈ unitSpherePlus n, IsMinOn (wrdG (hpEReal 2) ρ x) (unitSpherePlus n) w :=
    fun w hw v hv ↦ by change wrdG (hpEReal 2) ρ x w ≤ wrdG (hpEReal 2) ρ x v; rw [hG_zero w hw,
      hG_zero v hv]
  have hinner_eq : ∀ w ∈ unitSpherePlus n, ⟪x, w⟫_ℝ = α * EuclideanSpace.l1Norm w := fun w hw ↦ by
    rw [real_inner_smul_left, inner_onesVecH2_left, l1Norm_eq_sum_of_nonneg hw.2]
  have hinner_pos : ∀ w ∈ unitSpherePlus n, 0 < ⟪x, w⟫_ℝ := fun w hw ↦ by
    rw [hinner_eq w hw]
    exact mul_pos hα (lt_of_lt_of_le zero_lt_one (EuclideanSpace.one_le_l1Norm_of_norm_eq_one hw.1))
  have hF_eq : ∀ w ∈ unitSpherePlus n,
      wrdF (hpEReal 2) ρ x (⟪x, w⟫_ℝ • w) = wrdF (hpEReal 2) ρ x 0 := fun w hw ↦
    (wrdG_h2_dStep_eq_iff hw (hinner_pos w hw)).mpr (hG_zero w hw)
  rw [mem_proxOp_iff_wrd_of_pos (isScaleInvariant_hpEReal 2 n) (isSignedPermInvariant_hpEReal 2 n)
    (isProperLsc_hpEReal 2 n) hρ hx_mono hx_pos hw₀_mem (hmin_all w₀ hw₀_mem)]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨w, hw, _, _, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨w, hw, by rw [hinner_eq w hw]⟩
  · rintro (rfl | ⟨w, hw, rfl⟩)
    · exact Or.inl ⟨rfl, (hF_eq w₀ hw₀_mem).symm.le⟩
    · exact Or.inr ⟨w, hw, hmin_all w hw, (hF_eq w hw).le, by rw [hinner_eq w hw]⟩

/-- Third branch of the positive constant-vector characterization: if `ρ * α ^ 2 < 2`, then
`proxOp (hpEReal 2) (1 / ρ) (α • onesVecH2 n) = {0}`. -/
theorem mem_proxOp_h2_smul_onesVecH2_of_lt [NeZero n] {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (hlt : ρ * α ^ 2 < 2) (u : EuclideanSpace ℝ (Fin n)) :
    u ∈ proxOp (hpEReal 2) (1 / ρ) (α • onesVecH2 n) ↔ u = 0 := by
  let x : EuclideanSpace ℝ (Fin n) := α • onesVecH2 n
  have hx_mono : x ∈ monotoneCone n := smul_mem_monotoneCone hα.le (onesVecH2_mem_monotoneCone n)
  have hx_pos : ∀ i : Fin n, 0 < x i := fun i ↦ by simpa [x, onesVecH2_apply] using hα
  let w₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have hw₀_mem : w₀ ∈ unitSpherePlus n :=
    ⟨by simp [w₀], fun i ↦ by by_cases hi : i = 0 <;> simp [w₀, PiLp.single_apply, hi]⟩
  have hl1_w₀ : EuclideanSpace.l1Norm w₀ = 1 := by simp [w₀]
  have hmin_w₀ : IsMinOn (wrdG (hpEReal 2) ρ x) (unitSpherePlus n) w₀ := fun w hw ↦ by
    change wrdG (hpEReal 2) ρ x w₀ ≤ wrdG (hpEReal 2) ρ x w
    rw [wrdG_h2_smul_onesVecH2 ρ α hw₀_mem, wrdG_h2_smul_onesVecH2 ρ α hw, EReal.coe_le_coe_iff,
      hl1_w₀, one_pow]
    have h1 : 1 ≤ EuclideanSpace.l1Norm w ^ 2 :=
      one_le_pow₀ (EuclideanSpace.one_le_l1Norm_of_norm_eq_one hw.1)
    nlinarith
  have hinner_pos : 0 < ⟪x, w₀⟫_ℝ := by
    rw [real_inner_smul_left, inner_onesVecH2_left, ← l1Norm_eq_sum_of_nonneg hw₀_mem.2, hl1_w₀,
      mul_one]
    exact hα
  have hF_lt : wrdF (hpEReal 2) ρ x 0 < wrdF (hpEReal 2) ρ x (⟪x, w₀⟫_ℝ • w₀) := by
    rw [wrdG_h2_dStep_gt_iff hw₀_mem hinner_pos, wrdG_h2_smul_onesVecH2 ρ α hw₀_mem, hl1_w₀,
      one_pow]
    change ((0 : ℝ) : EReal) < (((1 / 2 : ℝ) * (2 - ρ * α ^ 2) * 1 : ℝ) : EReal)
    rw [EReal.coe_lt_coe_iff]
    linarith
  have hsub := proxOp_subset_nonnegOrthant_of_pos (isSignedPermInvariant_hpEReal 2 n)
    (isProperLsc_hpEReal 2 n) (one_div_pos.mpr hρ) hx_pos
  rw [show (u ∈ proxOp (hpEReal 2) (1 / ρ) x) ↔ (u ∈ proxOp (hpEReal 2) (1 / ρ) x ∩
      nonnegOrthant n) from ⟨fun hu ↦ ⟨hu, hsub hu⟩, fun hu ↦ hu.1⟩]
  exact mem_proxOp_inter_nonneg_eq_singleton_zero_of_lt (isScaleInvariant_hpEReal 2 n)
    (isSignedPermInvariant_hpEReal 2 n) (isProperLsc_hpEReal 2 n) hρ hx_mono hw₀_mem hmin_w₀
    hF_lt u

/-- Unified three-branch set characterization of `proxOp (hpEReal 2) (1 / ρ) (α • onesVecH2 n)`
for `0 < ρ` and `0 < α`. -/
theorem proxOp_h2_smul_onesVecH2_eq [NeZero n] {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α) :
    proxOp (hpEReal 2) (1 / ρ) (α • onesVecH2 n) =
      if 2 < ρ * α ^ 2 then {α • onesVecH2 n}
      else if ρ * α ^ 2 = 2 then
        insert 0 {(α * EuclideanSpace.l1Norm w) • w | w ∈ unitSpherePlus n}
      else {0} := by
  ext u
  rcases lt_trichotomy (ρ * α ^ 2) 2 with hlt | heq | hgt
  · rw [ite_eq_right (not_lt_of_gt hlt), ite_eq_right hlt.ne, Set.mem_singleton_iff]
    exact mem_proxOp_h2_smul_onesVecH2_of_lt hρ hα hlt u
  · rw [ite_eq_right (not_lt_of_ge heq.le), ite_eq_left heq, Set.mem_insert_iff,
      Set.mem_ofPred_eq]
    simpa [eq_comm] using mem_proxOp_h2_smul_onesVecH2_of_eq hρ hα heq u
  · rw [ite_eq_left hgt, Set.mem_singleton_iff]
    exact mem_proxOp_h2_smul_onesVecH2_of_gt hρ hα hgt u

end OriginAndConstantVectors

/-! ### 3. Special case $n = 2$ and Regions I, II, III (`thm:n=2`, `fig:Haar2-S-D`) -/

section DimensionTwo

private lemma unitSpherePlus_finTwo_eq_cos_sin {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ unitSpherePlus 2) :
    ∃ θ ∈ Set.Icc 0 (Real.pi / 2), w = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  let θ : ℝ := Real.arccos (w 0)
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    have hnorm := mem_unitSphere_iff.mp hw.1
    rw [← sq_eq_sq₀ (norm_nonneg w) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq] at hnorm
    simpa [Fin.sum_univ_two] using hnorm
  have hw0_le : w 0 ≤ 1 := by nlinarith [sq_nonneg (w 1), hw.2 0]
  have hw0_ge : -1 ≤ w 0 := by linarith [hw.2 0]
  refine ⟨θ, ⟨Real.arccos_nonneg _, Real.arccos_le_pi_div_two.mpr (hw.2 0)⟩, ?_⟩
  ext i
  fin_cases i
  · simp [θ, Real.cos_arccos hw0_ge hw0_le]
  · have hsin : Real.sin θ = w 1 := by
      rw [Real.sin_arccos]
      have h1 : 1 - w 0 ^ 2 = w 1 ^ 2 := by linarith
      rw [h1, Real.sqrt_sq (hw.2 1)]
    simp [hsin]

/-- Optimal angle $\theta^\star$ on $\mathbb{S}^1_+$ for $x \in \mathbb{R}^2_\downarrow$ not a
multiple of $\ve$. -/
noncomputable def thetaStarH2 (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 2 < ρ * x 0 * x 1 then
    (1 / 2 : ℝ) * Real.arctan (-2 * (2 - ρ * x 0 * x 1) / (ρ * (x 0 ^ 2 - x 1 ^ 2)))
  else 0

lemma thetaStarH2_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    thetaStarH2 ρ x =
      if 2 < ρ * x 0 * x 1 then
        (1 / 2 : ℝ) * Real.arctan (-2 * (2 - ρ * x 0 * x 1) / (ρ * (x 0 ^ 2 - x 1 ^ 2)))
      else 0 := rfl

lemma thetaStarH2_of_le {ρ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hle : ρ * x 0 * x 1 ≤ 2) :
    thetaStarH2 ρ x = 0 := by
  rw [thetaStarH2_def, ite_eq_right (not_lt.mpr hle)]

lemma thetaStarH2_of_gt {ρ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hgt : 2 < ρ * x 0 * x 1) :
    thetaStarH2 ρ x =
      (1 / 2 : ℝ) * Real.arctan (-2 * (2 - ρ * x 0 * x 1) / (ρ * (x 0 ^ 2 - x 1 ^ 2))) := by
  rw [thetaStarH2_def, ite_eq_left hgt]

/-- Candidate minimizer $\vw^\star = [\cos\theta^\star, \sin\theta^\star]^\top \in \mathbb{S}^1_+$
for $h_2$ in dimension two. -/
noncomputable def wStarH2 (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (thetaStarH2 ρ x), Real.sin (thetaStarH2 ρ x)]

lemma wStarH2_def (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    wStarH2 ρ x = WithLp.toLp 2 ![Real.cos (thetaStarH2 ρ x), Real.sin (thetaStarH2 ρ x)] := rfl

@[simp, grind =] lemma wStarH2_apply_zero (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    wStarH2 ρ x 0 = Real.cos (thetaStarH2 ρ x) := rfl

@[simp, grind =] lemma wStarH2_apply_one (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    wStarH2 ρ x 1 = Real.sin (thetaStarH2 ρ x) := rfl

lemma thetaStarH2_mem_Icc {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 2) :
    thetaStarH2 ρ x ∈ Set.Icc 0 (Real.pi / 4) := by
  by_cases hgt : 2 < ρ * x 0 * x 1
  · rw [thetaStarH2_of_gt hgt]
    have hx_lt : x 1 < x 0 := by
      simpa using head_gt_last_of_not_smul_onesVecH2 hx hnot
    have hden_pos : 0 < ρ * (x 0 ^ 2 - x 1 ^ 2) :=
      mul_pos hρ (sub_pos.mpr (sq_lt_sq' (by linarith [hx.1 0, hx.1 1]) hx_lt))
    have harg_pos : 0 < -2 * (2 - ρ * x 0 * x 1) / (ρ * (x 0 ^ 2 - x 1 ^ 2)) :=
      div_pos (by linarith) hden_pos
    have hat_pos : 0 < Real.arctan (-2 * (2 - ρ * x 0 * x 1) / (ρ * (x 0 ^ 2 - x 1 ^ 2))) :=
      Real.arctan_pos.mpr harg_pos
    have hat_lt : Real.arctan (-2 * (2 - ρ * x 0 * x 1) / (ρ * (x 0 ^ 2 - x 1 ^ 2))) <
        Real.pi / 2 := Real.arctan_lt_pi_div_two _
    exact ⟨by linarith, by linarith⟩
  · rw [thetaStarH2_of_le (not_lt.mp hgt)]
    exact ⟨le_rfl, by linarith [Real.pi_pos]⟩

lemma wStarH2_mem_unitSpherePlus {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 2) :
    wStarH2 ρ x ∈ unitSpherePlus 2 := by
  have hθ := thetaStarH2_mem_Icc hρ hx hnot
  have hθ_pi2 : thetaStarH2 ρ x ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [mem_unitSphere_iff, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [wStarH2]
  · fin_cases i
    · simp only [Fin.zero_eta, wStarH2_apply_zero]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ_pi2.1, Real.pi_pos], hθ_pi2.2⟩
    · simp only [Fin.mk_one, wStarH2_apply_one]
      exact Real.sin_nonneg_of_nonneg_of_le_pi hθ_pi2.1 (hθ_pi2.2.trans (by linarith [Real.pi_pos]))

private lemma sphereQuadObj_finTwo_cos_sin (ρ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    sphereQuadObj (A2 ρ x) 0 (WithLp.toLp 2 ![Real.cos θ, Real.sin θ]) =
      (1 - ρ / 4 * (x 0 ^ 2 + x 1 ^ 2)) -
        (ρ / 4 * (x 0 ^ 2 - x 1 ^ 2) * Real.cos (2 * θ) -
          (1 / 2 : ℝ) * (2 - ρ * x 0 * x 1) * Real.sin (2 * θ)) := by
  rw [sphereQuadObj_A2_eq, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  have hcos2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul]; linarith [Real.cos_sq_add_sin_sq θ]
  have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hsq : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  rw [hcos2, hsin2]
  change (Real.cos θ + Real.sin θ) ^ 2 - ρ / 2 * (Real.cos θ * x 0 + Real.sin θ * x 1) ^ 2 = _
  linear_combination (1 - ρ / 4 * (x 0 ^ 2 + x 1 ^ 2)) * hsq

private lemma wrdG_h2_finTwo_swap_lt {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 2)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ unitSpherePlus 2) (hlt : w 0 < w 1) :
    let w' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w 1, w 0]
    w' ∈ unitSpherePlus 2 ∧ wrdG (hpEReal 2) ρ x w' < wrdG (hpEReal 2) ρ x w := by
  intro w'
  have hw'_mem : w' ∈ unitSpherePlus 2 := by
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [mem_unitSphere_iff, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have hnorm := mem_unitSphere_iff.mp hw.1
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two] at hnorm
      simpa [w'] using add_comm (w 1 ^ 2) (w 0 ^ 2) ▸ hnorm
    · fin_cases i
      · exact hw.2 1
      · exact hw.2 0
  have hx_lt : x 1 < x 0 := by simpa using head_gt_last_of_not_smul_onesVecH2 hx hnot
  have hsum_eq : ∑ i : Fin 2, w' i = ∑ i : Fin 2, w i := by
    simp only [Fin.sum_univ_two, w', Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hinner_diff : ⟪x, w'⟫_ℝ - ⟪x, w⟫_ℝ = (x 0 - x 1) * (w 1 - w 0) := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, w',
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hinner_lt : ⟪x, w⟫_ℝ < ⟪x, w'⟫_ℝ := by nlinarith
  have hinner_nn : 0 ≤ ⟪x, w⟫_ℝ := inner_nonneg_of_mem_orthant hx.1 hw.2
  have hinner_sq : ⟪x, w⟫_ℝ ^ 2 < ⟪x, w'⟫_ℝ ^ 2 := by nlinarith
  refine ⟨hw'_mem, ?_⟩
  rw [wrdG_h2_eq_sphereQuadObj hw'_mem, wrdG_h2_eq_sphereQuadObj hw, EReal.coe_lt_coe_iff,
    sphereQuadObj_A2_eq, sphereQuadObj_A2_eq, hsum_eq]
  nlinarith

private lemma theta_le_pi_div_four_of_le {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (Real.pi / 2))
    (hle : Real.sin θ ≤ Real.cos θ) : θ ≤ Real.pi / 4 := by
  by_contra hgt
  have hlt : Real.pi / 4 < θ := not_le.mp hgt
  have hcos_lt : Real.cos θ < Real.cos (Real.pi / 4) :=
    Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩ hlt
  have hsin_gt : Real.sin (Real.pi / 4) < Real.sin θ :=
    Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩ hlt
  have hpi4 : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  linarith

/-- Global optimality and uniqueness of `wStarH2 ρ x` on `unitSpherePlus 2` for
`x ∈ monotoneCone 2` not a multiple of `onesVecH2 2`. -/
theorem isUniqueMinOn_wrdG_h2_finTwo {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 2)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ unitSpherePlus 2) :
    wrdG (hpEReal 2) ρ x (wStarH2 ρ x) ≤ wrdG (hpEReal 2) ρ x w ∧
      (wrdG (hpEReal 2) ρ x w ≤ wrdG (hpEReal 2) ρ x (wStarH2 ρ x) → w = wStarH2 ρ x) := by
  have hx_lt : x 1 < x 0 := by simpa using head_gt_last_of_not_smul_onesVecH2 hx hnot
  have ha_pos : 0 < ρ / 2 * (x 0 ^ 2 - x 1 ^ 2) :=
    mul_pos (half_pos hρ) (sub_pos.mpr (sq_lt_sq' (by linarith [hx.1 0, hx.1 1]) hx_lt))
  have hwStar_mem := wStarH2_mem_unitSpherePlus hρ hx hnot
  have hmin_of_ge : ∀ v ∈ unitSpherePlus 2, v 1 ≤ v 0 →
      wrdG (hpEReal 2) ρ x (wStarH2 ρ x) ≤ wrdG (hpEReal 2) ρ x v ∧
        (wrdG (hpEReal 2) ρ x v ≤ wrdG (hpEReal 2) ρ x (wStarH2 ρ x) → v = wStarH2 ρ x) := by
    intro v hv hv_ge
    obtain ⟨θ, hθ_pi2, rfl⟩ := unitSpherePlus_finTwo_eq_cos_sin hv
    have hθ_pi4 : θ ≤ Real.pi / 4 :=
      theta_le_pi_div_four_of_le hθ_pi2 (by simpa using hv_ge)
    have hθ_Icc : 2 * θ ∈ Set.Icc 0 (Real.pi / 2) := ⟨by linarith [hθ_pi2.1], by linarith⟩
    rw [wrdG_h2_eq_sphereQuadObj hwStar_mem, wrdG_h2_eq_sphereQuadObj hv, wStarH2_def,
      EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, sphereQuadObj_finTwo_cos_sin,
      sphereQuadObj_finTwo_cos_sin]
    by_cases hgt : 2 < ρ * x 0 * x 1
    · let a : ℝ := ρ / 2 * (x 0 ^ 2 - x 1 ^ 2)
      let b : ℝ := 2 - ρ * x 0 * x 1
      let t : ℝ := -b / a
      have ha : 0 < a := ha_pos
      have hb_neg : b < 0 := by dsimp [b]; linarith
      have ht_pos : 0 < t := div_pos (by linarith) ha
      let R : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
      have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
      have hθstar_eq : 2 * thetaStarH2 ρ x = Real.arctan t := by
        rw [thetaStarH2_of_gt hgt]
        change 2 * ((1 / 2 : ℝ) * Real.arctan (-2 * b / (ρ * (x 0 ^ 2 - x 1 ^ 2)))) =
          Real.arctan (-b / a)
        dsimp [a]; field_simp [ha_pos.ne']
      have hsqrt_rel : Real.sqrt (1 + t ^ 2) = R / a := by
        have h1 : 1 + t ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 := by
          dsimp [t]; field_simp [ha.ne']
        rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le]
      have hcos_star : Real.cos (2 * thetaStarH2 ρ x) = a / R := by
        rw [hθstar_eq, Real.cos_arctan, hsqrt_rel]; field_simp [ha.ne', hR_pos.ne']
      have hsin_star : Real.sin (2 * thetaStarH2 ρ x) = -b / R := by
        rw [hθstar_eq, Real.sin_arctan, hsqrt_rel]
        dsimp [t]; field_simp [ha.ne', hR_pos.ne']
      have hQ_eq : ∀ ψ : ℝ,
          ρ / 4 * (x 0 ^ 2 - x 1 ^ 2) * Real.cos (2 * ψ) -
            (1 / 2 : ℝ) * (2 - ρ * x 0 * x 1) * Real.sin (2 * ψ) =
          (R / 2) * Real.cos (2 * ψ - 2 * thetaStarH2 ρ x) := fun ψ ↦ by
        have ha2 : ρ / 4 * (x 0 ^ 2 - x 1 ^ 2) = a / 2 := by dsimp [a]; ring
        have hb2 : (1 / 2 : ℝ) * (2 - ρ * x 0 * x 1) = b / 2 := by dsimp [b]; ring
        rw [ha2, hb2, Real.cos_sub, hcos_star, hsin_star]
        field_simp [hR_pos.ne']
        ring
      have hdiff_cos : ∀ ψ : ℝ,
          Real.cos (2 * ψ - 2 * thetaStarH2 ρ x) ≤
            Real.cos (2 * thetaStarH2 ρ x - 2 * thetaStarH2 ρ x) := fun ψ ↦ by
        rw [sub_self, Real.cos_zero]; exact Real.cos_le_one _
      rw [hQ_eq (thetaStarH2 ρ x), hQ_eq θ]
      refine ⟨by nlinarith [hdiff_cos θ], fun hle ↦ ?_⟩
      have hcos_eq1 : Real.cos (2 * θ - 2 * thetaStarH2 ρ x) = 1 := by
        have hcos_ge1 : 1 ≤ Real.cos (2 * θ - 2 * thetaStarH2 ρ x) := by
          rw [sub_self, Real.cos_zero] at hle
          nlinarith
        exact le_antisymm (Real.cos_le_one _) hcos_ge1
      have hθstar_Icc := thetaStarH2_mem_Icc hρ hx hnot
      have hlt1 : -(2 * Real.pi) < 2 * θ - 2 * thetaStarH2 ρ x := by
        linarith [hθ_Icc.1, hθstar_Icc.2, Real.pi_pos]
      have hlt2 : 2 * θ - 2 * thetaStarH2 ρ x < 2 * Real.pi := by
        linarith [hθ_Icc.2, hθstar_Icc.1, Real.pi_pos]
      have hdiff0 : 2 * θ - 2 * thetaStarH2 ρ x = 0 :=
        (Real.cos_eq_one_iff_of_lt_of_lt hlt1 hlt2).mp hcos_eq1
      have hθ_eq : θ = thetaStarH2 ρ x := by linarith
      rw [hθ_eq]
    · have hle : ρ * x 0 * x 1 ≤ 2 := not_lt.mp hgt
      rw [thetaStarH2_of_le hle, mul_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
        sub_zero]
      have hcos_le : Real.cos (2 * θ) ≤ 1 := Real.cos_le_one _
      have hsin_nn : 0 ≤ Real.sin (2 * θ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ_Icc.1 (hθ_Icc.2.trans (by linarith [Real.pi_pos]))
      have hb_nn : 0 ≤ 2 - ρ * x 0 * x 1 := by linarith
      refine ⟨by nlinarith, fun hle_rev ↦ ?_⟩
      have hcos_eq1 : Real.cos (2 * θ) = 1 := by
        have hcos_ge1 : 1 ≤ Real.cos (2 * θ) := by nlinarith
        exact le_antisymm hcos_le hcos_ge1
      have hlt1 : -(2 * Real.pi) < 2 * θ := by linarith [hθ_Icc.1, Real.pi_pos]
      have hlt2 : 2 * θ < 2 * Real.pi := by linarith [hθ_Icc.2, Real.pi_pos]
      have h20 : 2 * θ = 0 := (Real.cos_eq_one_iff_of_lt_of_lt hlt1 hlt2).mp hcos_eq1
      have hθ0 : θ = 0 := by linarith
      rw [hθ0]; simp
  by_cases hw_ge : w 1 ≤ w 0
  · exact hmin_of_ge w hw hw_ge
  · have hlt : w 0 < w 1 := not_le.mp hw_ge
    obtain ⟨hw'_mem, hw'_lt⟩ := wrdG_h2_finTwo_swap_lt hρ hx hnot hw hlt
    have hge' := hmin_of_ge (WithLp.toLp 2 ![w 1, w 0]) hw'_mem (by simp [hlt.le])
    exact ⟨hge'.1.trans hw'_lt.le, fun hle ↦ absurd (hge'.1.trans_lt hw'_lt) (not_lt_of_ge hle)⟩

theorem isMinOn_wrdG_h2_finTwo {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 2) :
    IsMinOn (wrdG (hpEReal 2) ρ x) (unitSpherePlus 2) (wStarH2 ρ x) :=
  fun _ hw ↦ (isUniqueMinOn_wrdG_h2_finTwo hρ hx hnot hw).1

private lemma proxOp_h2_finTwo_subset_nonneg {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 2) :
    proxOp (hpEReal 2) (1 / ρ) x ⊆ nonnegOrthant 2 := by
  intro u hu i
  have hx0_pos : 0 < x 0 := head_pos_of_mem_monotoneCone hx (ne_zero_of_not_smul_onesVecH2 hnot)
  fin_cases i
  · exact nonneg_apply_of_mem_proxOp (isSignedPermInvariant_hpEReal 2 2) (isProperLsc_hpEReal 2 2)
      (one_div_pos.mpr hρ) hu hx0_pos
  · by_cases hx1 : 0 < x 1
    · exact nonneg_apply_of_mem_proxOp (isSignedPermInvariant_hpEReal 2 2) (isProperLsc_hpEReal 2 2)
        (one_div_pos.mpr hρ) hu hx1
    · have hx1_zero : x 1 = 0 := le_antisymm (not_lt.mp hx1) (hx.1 1)
      by_contra hu1_lt
      have hu1_ne : u 1 ≠ 0 := by
        intro h0; exact hu1_lt (le_of_eq h0.symm)
      let u' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u 0, 0]
      have hnorm_lt : ‖u' - x‖ ^ 2 < ‖u - x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        simp only [PiLp.sub_apply, u', Matrix.cons_val_zero, Matrix.cons_val_one, hx1_zero,
          sub_zero]
        nlinarith [sq_pos_of_ne_zero hu1_ne]
      have hhp_le : hpFun 2 u' ≤ hpFun 2 u := by
        have hu_ne : u ≠ 0 := fun h0 ↦ hu1_ne (by rw [h0]; rfl)
        have h1 : 1 ≤ hpFun 2 u := one_le_hpFun_of_ne_zero 2 hu_ne
        by_cases hu'0 : u' = 0
        · rw [hu'0, hpFun_zero]; linarith
        · have hu0_ne : u 0 ≠ 0 := fun h0 ↦ hu'0 (by ext j; fin_cases j <;> simp [u', h0])
          have hnorm_u' : ‖u'‖ = |u 0| := by
            rw [← sq_eq_sq₀ (norm_nonneg u') (abs_nonneg _), EuclideanSpace.real_norm_sq_eq,
              Fin.sum_univ_two, sq_abs]
            simp [u']
          have hl1_u' : EuclideanSpace.l1Norm u' = |u 0| := by
            rw [EuclideanSpace.l1Norm_def, Fin.sum_univ_two]; simp [u']
          rw [hpFun_ne_zero 2 hu'0, hl1_u', hnorm_u', div_self (abs_pos.mpr hu0_ne).ne', one_pow]
          exact h1
      have hmin := (mem_proxOp_inv_iff hρ).mp hu (Set.mem_univ u')
      simp only [Set.mem_ofPred_eq, hpEReal_def, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
      nlinarith

/-- Four-branch characterization of `proxOp (hpEReal 2) (1 / ρ) x` for `0 < ρ`,
`x ∈ monotoneCone 2`, and `¬ ∃ α, x = α • onesVecH2 2`. -/
theorem mem_proxOp_h2_finTwo_iff {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ monotoneCone 2) (hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 2)
    (u : EuclideanSpace ℝ (Fin 2)) :
    u ∈ proxOp (hpEReal 2) (1 / ρ) x ↔
      (ρ * x 0 * x 1 ≤ 2 ∧ ρ * x 0 ^ 2 < 2 ∧ u = 0) ∨
      (ρ * x 0 * x 1 ≤ 2 ∧ ρ * x 0 ^ 2 = 2 ∧
        (u = 0 ∨ u = x 0 • EuclideanSpace.single 0 1)) ∨
      (ρ * x 0 * x 1 ≤ 2 ∧ 2 < ρ * x 0 ^ 2 ∧ u = x 0 • EuclideanSpace.single 0 1) ∨
      (2 < ρ * x 0 * x 1 ∧ u = ⟪x, wStarH2 ρ x⟫_ℝ • wStarH2 ρ x) := by
  have hwStar_mem := wStarH2_mem_unitSpherePlus hρ hx hnot
  have hmin := isMinOn_wrdG_h2_finTwo hρ hx hnot
  have hsub := proxOp_h2_finTwo_subset_nonneg hρ hx hnot
  have hw_iff : u ∈ proxOp (hpEReal 2) (1 / ρ) x ↔
      (u = 0 ∧ wrdF (hpEReal 2) ρ x 0 ≤ wrdF (hpEReal 2) ρ x (⟪x, wStarH2 ρ x⟫_ℝ • wStarH2 ρ x)) ∨
      (∃ w' ∈ unitSpherePlus 2, IsMinOn (wrdG (hpEReal 2) ρ x) (unitSpherePlus 2) w' ∧
        wrdF (hpEReal 2) ρ x (⟪x, w'⟫_ℝ • w') ≤ wrdF (hpEReal 2) ρ x 0 ∧ u = ⟪x, w'⟫_ℝ • w') := by
    rw [show (u ∈ proxOp (hpEReal 2) (1 / ρ) x) ↔ (u ∈ proxOp (hpEReal 2) (1 / ρ) x ∩
        nonnegOrthant 2) from ⟨fun hu ↦ ⟨hu, hsub hu⟩, fun hu ↦ hu.1⟩]
    exact mem_proxOp_inter_nonneg_iff_wrd (isScaleInvariant_hpEReal 2 2)
      (isSignedPermInvariant_hpEReal 2 2) (isProperLsc_hpEReal 2 2) hρ hx hwStar_mem hmin u
  have hunique : ∀ w' ∈ unitSpherePlus 2, IsMinOn (wrdG (hpEReal 2) ρ x) (unitSpherePlus 2) w' →
      w' = wStarH2 ρ x := fun w' hw' hw'_min ↦
    (isUniqueMinOn_wrdG_h2_finTwo hρ hx hnot hw').2 (hw'_min hwStar_mem)
  have hinner_pos : 0 < ⟪x, wStarH2 ρ x⟫_ℝ :=
    inner_pos_of_isMinOn_wrdG (isSignedPermInvariant_hpEReal 2 2)
      (fun _ ↦ EReal.coe_ne_bot _) hρ hx (ne_zero_of_not_smul_onesVecH2 hnot) hwStar_mem hmin
      (EReal.coe_ne_top _)
  rw [hw_iff]
  by_cases hgt : 2 < ρ * x 0 * x 1
  · have hwStar_val_lt : wrdG (hpEReal 2) ρ x (wStarH2 ρ x) < 0 := by
      let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have he₀_mem : e₀ ∈ unitSpherePlus 2 :=
        ⟨by simp [e₀], fun i ↦ by by_cases hi : i = 0 <;> simp [e₀, PiLp.single_apply, hi]⟩
      have hle_e₀ := hmin he₀_mem
      have hx_lt : x 1 < x 0 := by simpa using head_gt_last_of_not_smul_onesVecH2 hx hnot
      have he₀_lt : wrdG (hpEReal 2) ρ x e₀ < 0 := by
        rw [wrdG_h2_eq_sphereQuadObj he₀_mem, sphereQuadObj_A2_eq]
        change ((_ : ℝ) : EReal) < ((0 : ℝ) : EReal)
        rw [EReal.coe_lt_coe_iff]
        have hsum_e₀ : ∑ i : Fin 2, e₀ i = 1 := by simp [e₀]
        have hinner_e₀ : ⟪x, e₀⟫_ℝ = x 0 := by simp [e₀, EuclideanSpace.inner_single_right]
        rw [hsum_e₀, hinner_e₀]
        have hsq_gt : x 0 * x 1 < x 0 ^ 2 := by nlinarith [hx.1 1]
        nlinarith
      exact hle_e₀.trans_lt he₀_lt
    have hF_lt :
        wrdF (hpEReal 2) ρ x (⟪x, wStarH2 ρ x⟫_ℝ • wStarH2 ρ x) < wrdF (hpEReal 2) ρ x 0 :=
      (wrdG_h2_dStep_lt_iff (monotoneCone_subset_nonnegOrthant 2 hx) hwStar_mem).mpr hwStar_val_lt
    constructor
    · rintro (⟨rfl, hle⟩ | ⟨w', hw', hw'_min, _, rfl⟩)
      · exact absurd hle (not_le_of_gt hF_lt)
      · rw [hunique w' hw' hw'_min]; exact Or.inr (Or.inr (Or.inr ⟨hgt, rfl⟩))
    · rintro (⟨hle, _⟩ | ⟨hle, _⟩ | ⟨hle, _⟩ | ⟨_, rfl⟩)
      · exact absurd hgt (not_lt.mpr hle)
      · exact absurd hgt (not_lt.mpr hle)
      · exact absurd hgt (not_lt.mpr hle)
      · exact Or.inr ⟨wStarH2 ρ x, hwStar_mem, hmin, hF_lt.le, rfl⟩
  · have hle : ρ * x 0 * x 1 ≤ 2 := not_lt.mp hgt
    have hwStar_eq_e₀ : wStarH2 ρ x = EuclideanSpace.single 0 1 := by
      ext i; fin_cases i
      · simp [thetaStarH2_of_le hle]
      · simp [thetaStarH2_of_le hle]
    have hinner_e₀ : ⟪x, wStarH2 ρ x⟫_ℝ = x 0 := by
      rw [hwStar_eq_e₀, EuclideanSpace.inner_single_right]
      simp
    have hG_e₀ : wrdG (hpEReal 2) ρ x (wStarH2 ρ x) =
        (((1 / 2 : ℝ) * (2 - ρ * x 0 ^ 2) : ℝ) : EReal) := by
      rw [wrdG_h2_eq_sphereQuadObj hwStar_mem, sphereQuadObj_A2_eq, hinner_e₀, hwStar_eq_e₀]
      congr 1; simp; ring
    rcases lt_trichotomy (ρ * x 0 ^ 2) 2 with hsq_lt | hsq_eq | hsq_gt
    · have hF_lt : wrdF (hpEReal 2) ρ x 0 <
          wrdF (hpEReal 2) ρ x (⟪x, wStarH2 ρ x⟫_ℝ • wStarH2 ρ x) := by
        rw [wrdG_h2_dStep_gt_iff hwStar_mem hinner_pos, hG_e₀]
        change ((0 : ℝ) : EReal) < (((1 / 2 : ℝ) * (2 - ρ * x 0 ^ 2) : ℝ) : EReal)
        rw [EReal.coe_lt_coe_iff]; linarith
      constructor
      · rintro (⟨rfl, _⟩ | ⟨w', hw', hw'_min, hle', _⟩)
        · exact Or.inl ⟨hle, hsq_lt, rfl⟩
        · rw [hunique w' hw' hw'_min] at hle'
          exact absurd hle' (not_le_of_gt hF_lt)
      · rintro (⟨_, _, rfl⟩ | ⟨_, hEq, _⟩ | ⟨_, hGt, _⟩ | ⟨hGt, _⟩)
        · exact Or.inl ⟨rfl, hF_lt.le⟩
        · linarith
        · linarith
        · exact absurd hGt (not_lt.mpr hle)
    · have hF_eq : wrdF (hpEReal 2) ρ x (⟪x, wStarH2 ρ x⟫_ℝ • wStarH2 ρ x) =
          wrdF (hpEReal 2) ρ x 0 := by
        rw [wrdG_h2_dStep_eq_iff hwStar_mem hinner_pos, hG_e₀, hsq_eq]
        simp
      constructor
      · rintro (⟨rfl, _⟩ | ⟨w', hw', hw'_min, _, rfl⟩)
        · exact Or.inr (Or.inl ⟨hle, hsq_eq, Or.inl rfl⟩)
        · rw [hunique w' hw' hw'_min, hwStar_eq_e₀, EuclideanSpace.inner_single_right]
          simp only [starRingEnd_apply, star_trivial, one_mul]
          exact Or.inr (Or.inl ⟨hle, hsq_eq, Or.inr trivial⟩)
      · rintro (⟨_, hLt, _⟩ | ⟨_, _, rfl | rfl⟩ | ⟨_, hGt, _⟩ | ⟨hGt, _⟩)
        · linarith
        · exact Or.inl ⟨rfl, hF_eq.symm.le⟩
        · exact Or.inr ⟨wStarH2 ρ x, hwStar_mem, hmin, hF_eq.le,
            by rw [hinner_e₀, hwStar_eq_e₀]⟩
        · linarith
        · exact absurd hGt (not_lt.mpr hle)
    · have hF_lt : wrdF (hpEReal 2) ρ x (⟪x, wStarH2 ρ x⟫_ℝ • wStarH2 ρ x) <
          wrdF (hpEReal 2) ρ x 0 := by
        rw [wrdG_h2_dStep_lt_iff (monotoneCone_subset_nonnegOrthant 2 hx) hwStar_mem, hG_e₀]
        change (((1 / 2 : ℝ) * (2 - ρ * x 0 ^ 2) : ℝ) : EReal) < ((0 : ℝ) : EReal)
        rw [EReal.coe_lt_coe_iff]; linarith
      constructor
      · rintro (⟨rfl, hle'⟩ | ⟨w', hw', hw'_min, _, rfl⟩)
        · exact absurd hle' (not_le_of_gt hF_lt)
        · rw [hunique w' hw' hw'_min, hwStar_eq_e₀, EuclideanSpace.inner_single_right]
          simp only [starRingEnd_apply, star_trivial, one_mul]
          exact Or.inr (Or.inr (Or.inl ⟨hle, hsq_gt, trivial⟩))
      · rintro (⟨_, hLt, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, rfl⟩ | ⟨hGt, _⟩)
        · linarith
        · linarith
        · exact Or.inr ⟨wStarH2 ρ x, hwStar_mem, hmin, hF_lt.le,
            by rw [hinner_e₀, hwStar_eq_e₀]⟩
        · exact absurd hGt (not_lt.mpr hle)

/-! #### Regions I, II, III for $\ell_0$ and $h_2$ on $\mathbb{R}^2_\downarrow$ (`fig:Haar2-S-D`) -/

/-- Region I for the $\ell_0$ proximity operator in $\mathbb{R}^2_\downarrow$:
`0 ≤ x 1 ≤ x 0 ≤ √(2/ρ)`. -/
def regionIL0 (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ Real.sqrt (2 / ρ)}

lemma regionIL0_def (ρ : ℝ) :
    regionIL0 ρ = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ x 0 ≤ Real.sqrt (2 / ρ)} :=
  rfl

/-- Region II for the $\ell_0$ proximity operator in $\mathbb{R}^2_\downarrow$:
`0 ≤ x 1 ≤ √(2/ρ) < x 0`. -/
def regionIIL0 (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 1 ∧ x 1 ≤ Real.sqrt (2 / ρ) ∧ Real.sqrt (2 / ρ) < x 0}

lemma regionIIL0_def (ρ : ℝ) :
    regionIIL0 ρ =
      {x : EuclideanSpace ℝ (Fin 2) |
        0 ≤ x 1 ∧ x 1 ≤ Real.sqrt (2 / ρ) ∧ Real.sqrt (2 / ρ) < x 0} :=
  rfl

/-- Region III for the $\ell_0$ proximity operator in $\mathbb{R}^2_\downarrow$:
`√(2/ρ) < x 1 ≤ x 0`. -/
def regionIIIL0 (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | Real.sqrt (2 / ρ) < x 1 ∧ x 1 ≤ x 0}

lemma regionIIIL0_def (ρ : ℝ) :
    regionIIIL0 ρ = {x : EuclideanSpace ℝ (Fin 2) | Real.sqrt (2 / ρ) < x 1 ∧ x 1 ≤ x 0} :=
  rfl

lemma regionL0_partition {ρ : ℝ} (hρ : 0 < ρ) :
    regionIL0 ρ ∪ regionIIL0 ρ ∪ regionIIIL0 ρ = monotoneCone 2 := by
  ext x
  simp only [Set.mem_union, regionIL0_def, regionIIL0_def, regionIIIL0_def, Set.mem_ofPred_eq,
    mem_monotoneCone_iff, mem_nonnegOrthant_iff]
  have hc_pos : 0 < Real.sqrt (2 / ρ) := Real.sqrt_pos.mpr (div_pos two_pos hρ)
  constructor
  · rintro ((⟨h1, h10, _⟩ | ⟨h1, _, h0⟩) | ⟨h1, h10⟩)
    · refine ⟨fun i ↦ by fin_cases i <;> dsimp <;> linarith, fun i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> simp at hij ⊢; linarith
    · refine ⟨fun i ↦ by fin_cases i <;> dsimp <;> linarith, fun i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> simp at hij ⊢; linarith
    · refine ⟨fun i ↦ by fin_cases i <;> dsimp <;> linarith, fun i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j <;> simp at hij ⊢; linarith
  · rintro ⟨hnn, hmono⟩
    have hx1 : 0 ≤ x 1 := hnn 1
    have hx10 : x 1 ≤ x 0 := hmono 0 1 (by decide)
    by_cases h0 : x 0 ≤ Real.sqrt (2 / ρ)
    · exact Or.inl (Or.inl ⟨hx1, hx10, h0⟩)
    · by_cases h1 : x 1 ≤ Real.sqrt (2 / ρ)
      · exact Or.inl (Or.inr ⟨hx1, h1, not_le.mp h0⟩)
      · exact Or.inr ⟨not_le.mp h1, hx10⟩

lemma regionL0_pairwise_disjoint (ρ : ℝ) :
    Disjoint (regionIL0 ρ) (regionIIL0 ρ) ∧
    Disjoint (regionIL0 ρ) (regionIIIL0 ρ) ∧
    Disjoint (regionIIL0 ρ) (regionIIIL0 ρ) := by
  refine ⟨Set.disjoint_left.mpr fun x h1 h2 ↦ ?_, Set.disjoint_left.mpr fun x h1 h2 ↦ ?_,
    Set.disjoint_left.mpr fun x h1 h2 ↦ ?_⟩
  · exact absurd h1.2.2 (not_le_of_gt h2.2.2)
  · linarith [h1.2.1, h1.2.2, h2.1]
  · exact absurd h1.2.1 (not_le_of_gt h2.1)

private lemma l0_finTwo_eq_of_coords {ρ : ℝ} {x u : EuclideanSpace ℝ (Fin 2)}
    (h0 : (Real.sqrt (2 / ρ) < |x 0| → u 0 = x 0) ∧
      (|x 0| = Real.sqrt (2 / ρ) → u 0 = 0 ∨ u 0 = x 0) ∧
      (|x 0| < Real.sqrt (2 / ρ) → u 0 = 0))
    (h1 : (Real.sqrt (2 / ρ) < |x 1| → u 1 = x 1) ∧
      (|x 1| = Real.sqrt (2 / ρ) → u 1 = 0 ∨ u 1 = x 1) ∧
      (|x 1| < Real.sqrt (2 / ρ) → u 1 = 0)) :
    ∀ i : Fin 2,
      (Real.sqrt (2 / ρ) < |x i| → u i = x i) ∧
      (|x i| = Real.sqrt (2 / ρ) → u i = 0 ∨ u i = x i) ∧
      (|x i| < Real.sqrt (2 / ρ) → u i = 0) := fun i ↦ by
  fin_cases i
  · exact h0
  · exact h1

/-- $\ell_0$ proximity operator at the corner $\sqrt{2/\rho}\ve$ of Region I. -/
theorem proxOp_l0_regionIL0_corner {ρ : ℝ} (hρ : 0 < ρ) :
    proxOp (l0EReal 2) (1 / ρ) (Real.sqrt (2 / ρ) • onesVecH2 2) =
      {0, Real.sqrt (2 / ρ) • onesVecH2 2,
        Real.sqrt (2 / ρ) • EuclideanSpace.single 0 1,
        Real.sqrt (2 / ρ) • EuclideanSpace.single 1 1} := by
  have hc_pos : 0 < Real.sqrt (2 / ρ) := Real.sqrt_pos.mpr (div_pos two_pos hρ)
  ext u
  rw [mem_proxOp_l0Norm_iff hρ]
  have h01 : ∀ i : Fin 2, |(Real.sqrt (2 / ρ) • onesVecH2 2) i| = Real.sqrt (2 / ρ) := fun i ↦ by
    simp only [PiLp.smul_apply, smul_eq_mul, onesVecH2_apply, mul_one, abs_of_pos hc_pos]
  constructor
  · intro h
    have hu0 : u 0 = 0 ∨ u 0 = Real.sqrt (2 / ρ) := by
      have h' := (h 0).2.1 (h01 0)
      simpa only [PiLp.smul_apply, smul_eq_mul, onesVecH2_apply, mul_one] using h'
    have hu1 : u 1 = 0 ∨ u 1 = Real.sqrt (2 / ρ) := by
      have h' := (h 1).2.1 (h01 1)
      simpa only [PiLp.smul_apply, smul_eq_mul, onesVecH2_apply, mul_one] using h'
    rcases hu0 with h0 | h0 <;> rcases hu1 with h1 | h1
    · left; ext i; fin_cases i
      · exact h0
      · exact h1
    · right; right; right; ext i; fin_cases i
      · simp [h0]
      · simp [h1]
    · right; right; left; ext i; fin_cases i
      · simp [h0]
      · simp [h1]
    · right; left; ext i; fin_cases i
      · simp [h0, onesVecH2_apply]
      · simp [h1, onesVecH2_apply]
  · rintro (rfl | rfl | rfl | rfl)
    · exact l0_finTwo_eq_of_coords
        ⟨fun h ↦ absurd h (by rw [h01 0]; exact lt_irrefl _), fun _ ↦ Or.inl rfl,
          fun h ↦ absurd h (by rw [h01 0]; exact lt_irrefl _)⟩
        ⟨fun h ↦ absurd h (by rw [h01 1]; exact lt_irrefl _), fun _ ↦ Or.inl rfl,
          fun h ↦ absurd h (by rw [h01 1]; exact lt_irrefl _)⟩
    · exact l0_finTwo_eq_of_coords
        ⟨fun h ↦ absurd h (by rw [h01 0]; exact lt_irrefl _), fun _ ↦ Or.inr rfl,
          fun h ↦ absurd h (by rw [h01 0]; exact lt_irrefl _)⟩
        ⟨fun h ↦ absurd h (by rw [h01 1]; exact lt_irrefl _), fun _ ↦ Or.inr rfl,
          fun h ↦ absurd h (by rw [h01 1]; exact lt_irrefl _)⟩
    · exact l0_finTwo_eq_of_coords
        ⟨fun h ↦ absurd h (by rw [h01 0]; exact lt_irrefl _),
          fun _ ↦ Or.inr (by simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
            Fin.isValue, ↓reduceIte, mul_one, onesVecH2_apply]),
          fun h ↦ absurd h (by rw [h01 0]; exact lt_irrefl _)⟩
        ⟨fun h ↦ absurd h (by rw [h01 1]; exact lt_irrefl _),
          fun _ ↦ Or.inl (by simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
            Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero]),
          fun h ↦ absurd h (by rw [h01 1]; exact lt_irrefl _)⟩
    · exact l0_finTwo_eq_of_coords
        ⟨fun h ↦ absurd h (by rw [h01 0]; exact lt_irrefl _),
          fun _ ↦ Or.inl (by simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
            Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero]),
          fun h ↦ absurd h (by rw [h01 0]; exact lt_irrefl _)⟩
        ⟨fun h ↦ absurd h (by rw [h01 1]; exact lt_irrefl _),
          fun _ ↦ Or.inr (by simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
            Fin.isValue, ↓reduceIte, mul_one, onesVecH2_apply]),
          fun h ↦ absurd h (by rw [h01 1]; exact lt_irrefl _)⟩

/-- $\ell_0$ proximity operator on Region I (`0 ≤ x 1 ≤ x 0 ≤ √(2/ρ)`), excluding the corner. -/
theorem proxOp_l0_regionIL0 {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ regionIL0 ρ) (hne : x ≠ Real.sqrt (2 / ρ) • onesVecH2 2) :
    proxOp (l0EReal 2) (1 / ρ) x =
      if x 0 = Real.sqrt (2 / ρ) then {0, x 0 • EuclideanSpace.single 0 1} else {0} := by
  have hx1_lt : x 1 < Real.sqrt (2 / ρ) := by
    refine lt_of_le_of_ne (hx.2.1.trans hx.2.2) fun h1 ↦ hne ?_
    ext i; fin_cases i <;>
      simp only [PiLp.smul_apply, smul_eq_mul, onesVecH2_apply, mul_one]
    · change x 0 = Real.sqrt (2 / ρ); linarith [hx.2.1, hx.2.2]
    · exact h1
  have hx0_nn : 0 ≤ x 0 := hx.1.trans hx.2.1
  have habs0 : |x 0| = x 0 := abs_of_nonneg hx0_nn
  have habs1 : |x 1| = x 1 := abs_of_nonneg hx.1
  ext u
  rw [mem_proxOp_l0Norm_iff hρ]
  split_ifs with heq
  · constructor
    · intro h
      have hu0 : u 0 = 0 ∨ u 0 = x 0 := (h 0).2.1 (by rw [habs0, heq])
      have hu1 : u 1 = 0 := (h 1).2.2 (by rw [habs1]; exact hx1_lt)
      rcases hu0 with h0 | h0
      · left; ext i; fin_cases i <;> simp [h0, hu1]
      · right; ext i; fin_cases i <;> simp [h0, hu1]
    · rintro (rfl | rfl)
      · exact l0_finTwo_eq_of_coords
          ⟨fun h ↦ absurd h (by rw [habs0, heq]; exact lt_irrefl _), fun _ ↦ Or.inl rfl,
            fun h ↦ absurd h (by rw [habs0, heq]; exact lt_irrefl _)⟩
          ⟨fun h ↦ absurd h (by rw [habs1]; exact not_lt_of_gt hx1_lt),
            fun h ↦ absurd h (by rw [habs1]; exact hx1_lt.ne), fun _ ↦ rfl⟩
      · exact l0_finTwo_eq_of_coords
          ⟨fun h ↦ absurd h (by rw [habs0, heq]; exact lt_irrefl _),
            fun _ ↦ Or.inr (by simp), fun h ↦ absurd h (by rw [habs0, heq]; exact lt_irrefl _)⟩
          ⟨fun h ↦ absurd h (by rw [habs1]; exact not_lt_of_gt hx1_lt),
            fun h ↦ absurd h (by rw [habs1]; exact hx1_lt.ne), fun _ ↦ by simp⟩
  · have hx0_lt : x 0 < Real.sqrt (2 / ρ) := lt_of_le_of_ne hx.2.2 heq
    constructor
    · intro h
      have hu0 : u 0 = 0 := (h 0).2.2 (by rw [habs0]; exact hx0_lt)
      have hu1 : u 1 = 0 := (h 1).2.2 (by rw [habs1]; exact hx1_lt)
      ext i; fin_cases i <;> simp [hu0, hu1]
    · rintro rfl
      exact l0_finTwo_eq_of_coords
        ⟨fun h ↦ absurd h (by rw [habs0]; exact not_lt_of_gt hx0_lt),
          fun h ↦ absurd h (by rw [habs0]; exact hx0_lt.ne), fun _ ↦ rfl⟩
        ⟨fun h ↦ absurd h (by rw [habs1]; exact not_lt_of_gt hx1_lt),
          fun h ↦ absurd h (by rw [habs1]; exact hx1_lt.ne), fun _ ↦ rfl⟩

/-- $\ell_0$ proximity operator on Region II (`0 ≤ x 1 ≤ √(2/ρ) < x 0`). -/
theorem proxOp_l0_regionIIL0 {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ regionIIL0 ρ) :
    proxOp (l0EReal 2) (1 / ρ) x =
      if x 1 = Real.sqrt (2 / ρ) then {x, x 0 • EuclideanSpace.single 0 1}
      else {x 0 • EuclideanSpace.single 0 1} := by
  have hx0_pos : 0 < x 0 := (Real.sqrt_pos.mpr (div_pos two_pos hρ)).trans hx.2.2
  have habs0 : |x 0| = x 0 := abs_of_pos hx0_pos
  have habs1 : |x 1| = x 1 := abs_of_nonneg hx.1
  ext u
  rw [mem_proxOp_l0Norm_iff hρ]
  split_ifs with heq
  · constructor
    · intro h
      have hu0 : u 0 = x 0 := (h 0).1 (by rw [habs0]; exact hx.2.2)
      have hu1 : u 1 = 0 ∨ u 1 = x 1 := (h 1).2.1 (by rw [habs1, heq])
      rcases hu1 with h1 | h1
      · right; ext i; fin_cases i <;> simp [hu0, h1]
      · left; ext i; fin_cases i <;> simp [hu0, h1]
    · rintro (rfl | rfl)
      · exact l0_finTwo_eq_of_coords
          ⟨fun _ ↦ rfl, fun h ↦ absurd h (by rw [habs0]; exact hx.2.2.ne'),
            fun h ↦ absurd h (by rw [habs0]; exact not_lt_of_gt hx.2.2)⟩
          ⟨fun h ↦ absurd h (by rw [habs1, heq]; exact lt_irrefl _), fun _ ↦ Or.inr rfl,
            fun h ↦ absurd h (by rw [habs1, heq]; exact lt_irrefl _)⟩
      · exact l0_finTwo_eq_of_coords
          ⟨fun _ ↦ by simp, fun h ↦ absurd h (by rw [habs0]; exact hx.2.2.ne'),
            fun h ↦ absurd h (by rw [habs0]; exact not_lt_of_gt hx.2.2)⟩
          ⟨fun h ↦ absurd h (by rw [habs1, heq]; exact lt_irrefl _),
            fun _ ↦ Or.inl (by simp), fun h ↦ absurd h (by rw [habs1, heq]; exact lt_irrefl _)⟩
  · have hx1_lt : x 1 < Real.sqrt (2 / ρ) := lt_of_le_of_ne hx.2.1 heq
    constructor
    · intro h
      have hu0 : u 0 = x 0 := (h 0).1 (by rw [habs0]; exact hx.2.2)
      have hu1 : u 1 = 0 := (h 1).2.2 (by rw [habs1]; exact hx1_lt)
      ext i; fin_cases i <;> simp [hu0, hu1]
    · rintro rfl
      exact l0_finTwo_eq_of_coords
        ⟨fun _ ↦ by simp, fun h ↦ absurd h (by rw [habs0]; exact hx.2.2.ne'),
          fun h ↦ absurd h (by rw [habs0]; exact not_lt_of_gt hx.2.2)⟩
        ⟨fun h ↦ absurd h (by rw [habs1]; exact not_lt_of_gt hx1_lt),
          fun h ↦ absurd h (by rw [habs1]; exact hx1_lt.ne), fun _ ↦ by simp⟩

/-- $\ell_0$ proximity operator on Region III (`√(2/ρ) < x 1 ≤ x 0`). -/
theorem proxOp_l0_regionIIIL0 {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ regionIIIL0 ρ) :
    proxOp (l0EReal 2) (1 / ρ) x = {x} := by
  have hc_pos : 0 < Real.sqrt (2 / ρ) := Real.sqrt_pos.mpr (div_pos two_pos hρ)
  have hx1_pos : 0 < x 1 := hc_pos.trans hx.1
  have hx0_pos : 0 < x 0 := hx1_pos.trans_le hx.2
  have habs0 : |x 0| = x 0 := abs_of_pos hx0_pos
  have habs1 : |x 1| = x 1 := abs_of_pos hx1_pos
  ext u
  rw [mem_proxOp_l0Norm_iff hρ]
  constructor
  · intro h
    have hu0 : u 0 = x 0 := (h 0).1 (by rw [habs0]; exact hx.1.trans_le hx.2)
    have hu1 : u 1 = x 1 := (h 1).1 (by rw [habs1]; exact hx.1)
    ext i; fin_cases i <;> simp [hu0, hu1]
  · rintro rfl
    have h0 := hx.1.trans_le hx.2
    exact l0_finTwo_eq_of_coords
      ⟨fun _ ↦ rfl, fun h ↦ absurd h (by rw [habs0]; exact h0.ne'),
        fun h ↦ absurd h (by rw [habs0]; exact not_lt_of_gt h0)⟩
      ⟨fun _ ↦ rfl, fun h ↦ absurd h (by rw [habs1]; exact hx.1.ne'),
        fun h ↦ absurd h (by rw [habs1]; exact not_lt_of_gt hx.1)⟩

/-- Region I for $h_2$ on $\mathbb{R}^2_\downarrow \setminus \{\alpha \ve\}$:
`0 ≤ x 1 < x 0 ≤ √(2/ρ)`. -/
def regionIH2 (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 1 ∧ x 1 < x 0 ∧ x 0 ≤ Real.sqrt (2 / ρ)}

lemma regionIH2_def (ρ : ℝ) :
    regionIH2 ρ = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1 ∧ x 1 < x 0 ∧ x 0 ≤ Real.sqrt (2 / ρ)} :=
  rfl

/-- Region II for $h_2$ on $\mathbb{R}^2_\downarrow \setminus \{\alpha \ve\}$:
`0 ≤ x 1 ≤ 2 / (ρ * x 0)` and `√(2/ρ) < x 0`. -/
def regionIIH2 (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 1 ∧ x 1 ≤ 2 / (ρ * x 0) ∧ Real.sqrt (2 / ρ) < x 0}

lemma regionIIH2_def (ρ : ℝ) :
    regionIIH2 ρ =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1 ∧ x 1 ≤ 2 / (ρ * x 0) ∧ Real.sqrt (2 / ρ) < x 0} :=
  rfl

/-- Region III for $h_2$ on $\mathbb{R}^2_\downarrow \setminus \{\alpha \ve\}$:
`2 / (ρ * x 0) < x 1 < x 0` and `√(2/ρ) < x 0`. -/
def regionIIIH2 (ρ : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 2 / (ρ * x 0) < x 1 ∧ x 1 < x 0 ∧ Real.sqrt (2 / ρ) < x 0}

lemma regionIIIH2_def (ρ : ℝ) :
    regionIIIH2 ρ =
      {x : EuclideanSpace ℝ (Fin 2) |
        2 / (ρ * x 0) < x 1 ∧ x 1 < x 0 ∧ Real.sqrt (2 / ρ) < x 0} :=
  rfl

lemma regionH2_partition {ρ : ℝ} (hρ : 0 < ρ) :
    regionIH2 ρ ∪ regionIIH2 ρ ∪ regionIIIH2 ρ =
      {x ∈ monotoneCone 2 | ¬ ∃ α : ℝ, x = α • onesVecH2 2} := by
  have hc_pos : 0 < Real.sqrt (2 / ρ) := Real.sqrt_pos.mpr (div_pos two_pos hρ)
  have hc_sq : Real.sqrt (2 / ρ) ^ 2 = 2 / ρ := Real.sq_sqrt (div_pos two_pos hρ).le
  ext x
  simp only [Set.mem_union, regionIH2_def, regionIIH2_def, regionIIIH2_def, Set.mem_ofPred_eq,
    mem_monotoneCone_iff, mem_nonnegOrthant_iff]
  constructor
  · rintro ((⟨h1, h10, _⟩ | ⟨h1, hle, h0⟩) | ⟨hgt, h10, h0⟩)
    · refine ⟨⟨fun i ↦ by fin_cases i <;> dsimp <;> linarith, fun i j hij ↦ ?_⟩, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp at hij ⊢; linarith
      · rintro ⟨α, rfl⟩; simp at h10
    · have hx0_pos : 0 < x 0 := hc_pos.trans h0
      have hx0_sq : 2 / ρ < x 0 ^ 2 := by
        rw [← hc_sq]; exact sq_lt_sq' (by linarith) h0
      have hdiv_lt : 2 / (ρ * x 0) < x 0 := by
        rw [div_lt_iff₀ (mul_pos hρ hx0_pos)]
        have h1 : 2 < ρ * x 0 ^ 2 := (div_lt_iff₀' hρ).mp hx0_sq
        nlinarith
      have h10 : x 1 < x 0 := hle.trans_lt hdiv_lt
      refine ⟨⟨fun i ↦ by fin_cases i <;> dsimp <;> linarith, fun i j hij ↦ ?_⟩, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp at hij ⊢; linarith
      · rintro ⟨α, rfl⟩; simp at h10
    · have h1_pos : 0 < x 1 := (div_pos two_pos (mul_pos hρ (hc_pos.trans h0))).trans hgt
      refine ⟨⟨fun i ↦ by fin_cases i <;> dsimp <;> linarith, fun i j hij ↦ ?_⟩, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp at hij ⊢; linarith
      · rintro ⟨α, rfl⟩; simp at h10
  · rintro ⟨⟨hnn, hmono⟩, hnot⟩
    have hx1 : 0 ≤ x 1 := hnn 1
    have hx10 : x 1 < x 0 := by
      refine lt_of_le_of_ne (hmono 0 1 (by decide)) fun heq ↦ hnot ⟨x 0, ?_⟩
      ext i; fin_cases i <;> simp [onesVecH2_apply, heq]
    by_cases h0 : x 0 ≤ Real.sqrt (2 / ρ)
    · exact Or.inl (Or.inl ⟨hx1, hx10, h0⟩)
    · have h0_gt : Real.sqrt (2 / ρ) < x 0 := not_le.mp h0
      by_cases h1 : x 1 ≤ 2 / (ρ * x 0)
      · exact Or.inl (Or.inr ⟨hx1, h1, h0_gt⟩)
      · exact Or.inr ⟨not_le.mp h1, hx10, h0_gt⟩

lemma regionH2_pairwise_disjoint (ρ : ℝ) :
    Disjoint (regionIH2 ρ) (regionIIH2 ρ) ∧
    Disjoint (regionIH2 ρ) (regionIIIH2 ρ) ∧
    Disjoint (regionIIH2 ρ) (regionIIIH2 ρ) := by
  refine ⟨Set.disjoint_left.mpr fun x h1 h2 ↦ absurd h1.2.2 (not_le_of_gt h2.2.2),
    Set.disjoint_left.mpr fun x h1 h2 ↦ absurd h1.2.2 (not_le_of_gt h2.2.2),
    Set.disjoint_left.mpr fun x h1 h2 ↦ absurd h1.2.1 (not_le_of_gt h2.1)⟩

/-- $h_2$ proximity operator on Region I (`0 ≤ x 1 < x 0 ≤ √(2/ρ)`). -/
theorem proxOp_h2_regionIH2 {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ regionIH2 ρ) :
    proxOp (hpEReal 2) (1 / ρ) x =
      if x 0 = Real.sqrt (2 / ρ) then {0, x 0 • EuclideanSpace.single 0 1} else {0} := by
  have hmem : x ∈ {y ∈ monotoneCone 2 | ¬ ∃ α : ℝ, y = α • onesVecH2 2} := by
    rw [← regionH2_partition hρ]; exact Or.inl (Or.inl hx)
  have hx_mono : x ∈ monotoneCone 2 := hmem.1
  have hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 2 := hmem.2
  have hc_sq : Real.sqrt (2 / ρ) ^ 2 = 2 / ρ := Real.sq_sqrt (div_pos two_pos hρ).le
  have hx0_sq_le : ρ * x 0 ^ 2 ≤ 2 := by
    have hsq : x 0 ^ 2 ≤ Real.sqrt (2 / ρ) ^ 2 :=
      sq_le_sq' (by linarith [hx.1, hx.2.1, Real.sqrt_nonneg (2 / ρ)]) hx.2.2
    rw [hc_sq] at hsq
    exact (le_div_iff₀' hρ).mp hsq
  have hprod_le : ρ * x 0 * x 1 ≤ 2 := by
    have hx0_nn : 0 ≤ x 0 := hx.1.trans hx.2.1.le
    have h1 : ρ * x 0 * x 1 ≤ ρ * x 0 ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hx.2.1.le (mul_nonneg hρ.le hx0_nn)
      linarith [show ρ * x 0 * x 0 = ρ * x 0 ^ 2 by ring]
    linarith
  ext u
  rw [mem_proxOp_h2_finTwo_iff hρ hx_mono hnot u]
  split_ifs with heq
  · have hx0_sq : ρ * x 0 ^ 2 = 2 := by
      rw [heq, hc_sq]; field_simp [hρ.ne']
    constructor
    · rintro (⟨_, hlt, _⟩ | ⟨_, _, hmem'⟩ | ⟨_, hgt, _⟩ | ⟨hgt, _⟩)
      · linarith
      · exact hmem'
      · linarith
      · linarith
    · rintro (rfl | rfl)
      · exact Or.inr (Or.inl ⟨hprod_le, hx0_sq, Or.inl rfl⟩)
      · exact Or.inr (Or.inl ⟨hprod_le, hx0_sq, Or.inr rfl⟩)
  · have hx0_lt : x 0 < Real.sqrt (2 / ρ) := lt_of_le_of_ne hx.2.2 heq
    have hx0_sq_lt : ρ * x 0 ^ 2 < 2 := by
      have hsq : x 0 ^ 2 < Real.sqrt (2 / ρ) ^ 2 :=
        sq_lt_sq' (by linarith [hx.1, hx.2.1, Real.sqrt_nonneg (2 / ρ)]) hx0_lt
      rw [hc_sq] at hsq
      exact (lt_div_iff₀' hρ).mp hsq
    constructor
    · rintro (⟨_, _, rfl⟩ | ⟨_, heq', _⟩ | ⟨_, hgt', _⟩ | ⟨hgt', _⟩)
      · rfl
      · linarith
      · linarith
      · linarith
    · rintro rfl
      exact Or.inl ⟨hprod_le, hx0_sq_lt, rfl⟩

/-- $h_2$ proximity operator on Region II (`0 ≤ x 1 ≤ 2 / (ρ * x 0)`, `√(2/ρ) < x 0`). -/
theorem proxOp_h2_regionIIH2 {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ regionIIH2 ρ) :
    proxOp (hpEReal 2) (1 / ρ) x = {x 0 • EuclideanSpace.single 0 1} := by
  have hmem : x ∈ {y ∈ monotoneCone 2 | ¬ ∃ α : ℝ, y = α • onesVecH2 2} := by
    rw [← regionH2_partition hρ]; exact Or.inl (Or.inr hx)
  have hx_mono : x ∈ monotoneCone 2 := hmem.1
  have hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 2 := hmem.2
  have hc_pos : 0 < Real.sqrt (2 / ρ) := Real.sqrt_pos.mpr (div_pos two_pos hρ)
  have hc_sq : Real.sqrt (2 / ρ) ^ 2 = 2 / ρ := Real.sq_sqrt (div_pos two_pos hρ).le
  have hx0_pos : 0 < x 0 := hc_pos.trans hx.2.2
  have hx0_sq_gt : 2 < ρ * x 0 ^ 2 := by
    have hsq : Real.sqrt (2 / ρ) ^ 2 < x 0 ^ 2 :=
      sq_lt_sq' (by linarith) hx.2.2
    rw [hc_sq] at hsq
    exact (div_lt_iff₀' hρ).mp hsq
  have hprod_le : ρ * x 0 * x 1 ≤ 2 := by
    have h := (le_div_iff₀ (mul_pos hρ hx0_pos)).mp hx.2.1
    linarith
  ext u
  rw [mem_proxOp_h2_finTwo_iff hρ hx_mono hnot u, Set.mem_singleton_iff]
  constructor
  · rintro (⟨_, hlt, _⟩ | ⟨_, heq, _⟩ | ⟨_, _, rfl⟩ | ⟨hgt, _⟩)
    · linarith
    · linarith
    · rfl
    · linarith
  · rintro rfl
    exact Or.inr (Or.inr (Or.inl ⟨hprod_le, hx0_sq_gt, rfl⟩))

/-- $h_2$ proximity operator on Region III (`2 / (ρ * x 0) < x 1 < x 0`, `√(2/ρ) < x 0`). -/
theorem proxOp_h2_regionIIIH2 {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ regionIIIH2 ρ) :
    proxOp (hpEReal 2) (1 / ρ) x = {⟪x, wStarH2 ρ x⟫_ℝ • wStarH2 ρ x} := by
  have hmem : x ∈ {y ∈ monotoneCone 2 | ¬ ∃ α : ℝ, y = α • onesVecH2 2} := by
    rw [← regionH2_partition hρ]; exact Or.inr hx
  have hx_mono : x ∈ monotoneCone 2 := hmem.1
  have hnot : ¬ ∃ α : ℝ, x = α • onesVecH2 2 := hmem.2
  have hc_pos : 0 < Real.sqrt (2 / ρ) := Real.sqrt_pos.mpr (div_pos two_pos hρ)
  have hx0_pos : 0 < x 0 := hc_pos.trans hx.2.2
  have hprod_gt : 2 < ρ * x 0 * x 1 := by
    have h := (div_lt_iff₀ (mul_pos hρ hx0_pos)).mp hx.1
    linarith
  ext u
  rw [mem_proxOp_h2_finTwo_iff hρ hx_mono hnot u, Set.mem_singleton_iff]
  constructor
  · rintro (⟨hle, _⟩ | ⟨hle, _⟩ | ⟨hle, _⟩ | ⟨_, rfl⟩)
    · linarith
    · linarith
    · linarith
    · rfl
  · rintro rfl
    exact Or.inr (Or.inr (Or.inr ⟨hprod_gt, rfl⟩))

/-- $h_2$ proximity operator on the diagonal line $x = \alpha \ve$ in $\mathbb{R}^2_\downarrow$
($0 \le \alpha$). -/
theorem proxOp_h2_finTwo_diag {ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 ≤ α) :
    proxOp (hpEReal 2) (1 / ρ) (α • onesVecH2 2) =
      if α < Real.sqrt (2 / ρ) then {0}
      else if α = Real.sqrt (2 / ρ) then
        insert 0 {(α * EuclideanSpace.l1Norm w) • w | w ∈ unitSpherePlus 2}
      else {α • onesVecH2 2} := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have hc_pos : 0 < Real.sqrt (2 / ρ) := Real.sqrt_pos.mpr (div_pos two_pos hρ)
    rw [zero_smul, proxOp_h2_zero hρ, ite_eq_left hc_pos]
  · have hc_sq : Real.sqrt (2 / ρ) ^ 2 = 2 / ρ := Real.sq_sqrt (div_pos two_pos hρ).le
    rw [proxOp_h2_smul_onesVecH2_eq hρ hα_pos]
    rcases lt_trichotomy α (Real.sqrt (2 / ρ)) with hlt | heq | hgt
    · have h1 : ρ * α ^ 2 < 2 := by
        have hsq : α ^ 2 < Real.sqrt (2 / ρ) ^ 2 := sq_lt_sq' (by linarith) hlt
        rw [hc_sq] at hsq; exact (lt_div_iff₀' hρ).mp hsq
      rw [ite_eq_left hlt, ite_eq_right (not_lt.mpr h1.le), ite_eq_right h1.ne]
    · have h1 : ρ * α ^ 2 = 2 := by rw [heq, hc_sq]; field_simp [hρ.ne']
      rw [ite_eq_right (not_lt.mpr heq.ge), ite_eq_left heq,
        ite_eq_right (not_lt.mpr h1.le), ite_eq_left h1]
    · have h1 : 2 < ρ * α ^ 2 := by
        have hsq : Real.sqrt (2 / ρ) ^ 2 < α ^ 2 :=
          sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 / ρ)]) hgt
        rw [hc_sq] at hsq; exact (div_lt_iff₀' hρ).mp hsq
      rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_right hgt.ne', ite_eq_left h1]

end DimensionTwo

end Papers.arxiv_2404_00713
