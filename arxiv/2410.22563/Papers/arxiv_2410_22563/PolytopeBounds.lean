module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Ghosh, David J. W. Simpson,
   "Robust chaos in $\mathbb{R}^n$", arXiv:2410.22563 (v1), https://arxiv.org/abs/2410.22563.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22563.Bounds

/-!
# Vertex and Intersection Estimates for the Forward-Invariant Polytope `Ω`

This module establishes the coordinate and image estimates for the vertices `P^{(s)}` and `C` and
switching-manifold intersections `Q^{(s)}` of the candidate forward-invariant polytope `Ω` for the
`n`-dimensional border-collision normal form (BCNF): an interior characterization of the
coordinate slab `H`, perturbation bounds on `P^{(s)}_1` and `C_1` (including a concrete
counterexample verifying the sharp `ε < 1 / 3` threshold for the `C_1` perturbation bound), strict
slab-interior inclusions for `f(P^{(s)})` and `f(C)`, and the coordinate inequalities showing that
each `f(Q^{(s)})` lies strictly between `K` and `C` and strictly inside the cross-section spanned
by the edges from `C` to `P^{(t)}`. All results are proved under standard Lean axioms.

## Main declarations

* `mem_interior_slabH_iff`: characterization of `interior (slabH n α r)` via strict coordinate
  inequalities.
* `abs_firstCoord_vertexP_add_le`, `firstCoord_vertexP_bounds`, `bcnfMap_vertexP_mem`:
  perturbation and sign bounds on `P^{(s)}_1` and inclusion `f(P^{(s)}) ∈ E ∩ int(H)`.
* `abs_vertexC1_sub_le`, `counterexample_C1Bounds`, `vertexC1_pos`, `bcnfMap_vertexC_mem`:
  perturbation bound on `C_1` (under the sharp `ε < 1 / 3` condition), counterexample for
  `1 / 3 < ε < 1`, positivity of `C_1`, and inclusion `f(C) ∈ E ∩ int(H)`.
* `bcnfMap_intersectionQ_apply`, `r_mul_pred_lt_one_tenth_of_rC`,
  `firstCoord_bcnfMap_intersectionQ_pos`, `one_sub_inv_vertexC1_gt`, `one_lt_vertexC1`,
  `abs_vertexP_second_div_lt`, `vertexC1_sub_vertexP_ratio_gt`,
  `vertexC1_sub_firstCoord_bcnfMap_intersectionQ_gt`,
  `firstCoord_bcnfMap_intersectionQ_lt_vertexC1`, `bcnfMap_intersectionQ_coord_lt_W`:
  coordinate formula and strict geometric inequalities for `f(Q^{(s)})`.

## Source correspondence

* `\label{le:P1Bound}`, `\label{eq:P1Bound}`: `abs_firstCoord_vertexP_add_le`.
* `\label{pr:fPsInOmega}`, `\label{eq:PinOmegaProof1}`: `firstCoord_vertexP_bounds`,
  `bcnfMap_vertexP_mem`.
* `\label{le:C1Bounds}`, `\label{eq:C1Bound}`: `abs_vertexC1_sub_le`, `counterexample_C1Bounds`.
* `\label{pr:fCInOmega}`: `vertexC1_pos`, `bcnfMap_vertexC_mem`.
* `\label{eq:fQ}`, `\label{le:gQs1}`, `\label{le:QsPart1}`, `\label{eq:Qspart1}`,
  `\label{eq:phi}`, `\label{le:QsPart2}`, `\label{eq:Qspart2}`, `\label{le:QsPart3}`,
  `\label{eq:Qspart3}`, `\label{eq:gQsinOmegaProof2}`, `\label{eq:gQsinOmegaProof20}`:
  `bcnfMap_intersectionQ_apply`, `firstCoord_bcnfMap_intersectionQ_pos`,
  `one_sub_inv_vertexC1_gt`, `one_lt_vertexC1`, `abs_vertexP_second_div_lt`,
  `vertexC1_sub_vertexP_ratio_gt`, `vertexC1_sub_firstCoord_bcnfMap_intersectionQ_gt`,
  `firstCoord_bcnfMap_intersectionQ_lt_vertexC1`, `bcnfMap_intersectionQ_coord_lt_W`.
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.arxiv_2410_22563

private lemma nat_sub_one_cast {n : ℕ} (hn : 2 ≤ n) :
    ((n - 1 : ℕ) : ℝ) = (n - 1 : ℝ) := by
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

private lemma nat_sub_div_succ_lt {n : ℕ} (hn : 2 ≤ n) {i : Fin n} (hi : 1 ≤ i.val) :
    ((n - 1 - i.val : ℕ) : ℝ) / ((i.val + 1 : ℕ) : ℝ) < (n - 1 : ℝ) / 2 := by
  rw [← nat_sub_one_cast hn, div_lt_div_iff₀ (by positivity) (by norm_num)]
  have hnat : (n - 1 - i.val) * 2 < (n - 1) * (i.val + 1) := by
    have hlt : (n - 1 - i.val) * 2 < (n - 1) * 2 := by
      have := i.isLt
      omega
    exact lt_of_lt_of_le hlt (Nat.mul_le_mul_left (n - 1) (by omega))
  exact_mod_cast hnat

private lemma nat_sub_mul_r_div_succ_le {n : ℕ} {r : ℝ} (hn : 2 ≤ n) (hr : 0 < r)
    (hrm : r * (n - 1 : ℝ) ≤ 1 / 10) {i : Fin n} (hi : 1 ≤ i.val) :
    ((n - 1 - i.val : ℕ) : ℝ) * r / ((i.val + 1 : ℕ) : ℝ) ≤ 1 / 20 := by
  have hratio := (nat_sub_div_succ_lt hn hi).le
  calc
    ((n - 1 - i.val : ℕ) : ℝ) * r / ((i.val + 1 : ℕ) : ℝ)
      = (((n - 1 - i.val : ℕ) : ℝ) / ((i.val + 1 : ℕ) : ℝ)) * r := by ring
    _ ≤ ((n - 1 : ℝ) / 2) * r := mul_le_mul_of_nonneg_right hratio hr.le
    _ = r * (n - 1 : ℝ) / 2 := by ring
    _ ≤ 1 / 20 := by linarith

private lemma choose_succ_div {n : ℕ} (i : Fin n) :
    ((n - 1).choose (i.val + 1) : ℝ) =
      ((n - 1).choose i.val : ℝ) * ((n - 1 - i.val : ℕ) : ℝ) / ((i.val + 1 : ℕ) : ℝ) := by
  have hcast :
      ((n - 1).choose (i.val + 1) : ℝ) * ((i.val + 1 : ℕ) : ℝ) =
        ((n - 1).choose i.val : ℝ) * ((n - 1 - i.val : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq (n - 1) i.val
  exact (eq_div_iff (by positivity : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ)).ne').mpr hcast

private lemma choose_pos_of_fin {n : ℕ} (i : Fin n) :
    (0 : ℝ) < ((n - 1).choose i.val : ℝ) := by
  have := i.isLt
  exact_mod_cast Nat.choose_pos (by omega : i.val ≤ n - 1)

/-- Under `IsOneDirectionExpanding`, the ambient dimension satisfies `1 < n`. -/
lemma one_lt_of_isOneDirectionExpanding {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ} (h : IsOneDirectionExpanding aL aR α β r lamL lamR) :
    1 < n := by
  have := ((isOneDirectionExpanding_def ..).mp h).1
  omega

/-! ### Interior Characterization of the Coordinate Slab `H` -/

/-- A point `x ∈ ℝ^n` lies in the interior of the coordinate slab `H` if and only if every
coordinate `i ≥ 2` satisfies the strict inequality `|x_i| < M_i r^{i - 1}` (`\label{eq:H}`). -/
lemma mem_interior_slabH_iff {n : ℕ} {α r : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interior (slabH n α r) ↔
      ∀ i : Fin n, 1 ≤ i.val → |x i| < boundM n α i.val * r ^ i.val := by
  constructor
  · intro hx i hi
    rcases Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx) with ⟨δ, hδ, hball⟩
    let s : ℝ := if 0 ≤ x i then 1 else -1
    let y : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun j ↦ if j = i then x i + (δ / 2) * s else x j
    have hy_dist : dist y x < δ := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsum : ∑ j : Fin n, ‖(y - x) j‖ ^ 2 = (δ / 2) ^ 2 := by
        rw [Finset.sum_eq_single i]
        · have hyi : (y - x) i = (δ / 2) * s := by
            change y i - x i = (δ / 2) * s
            simp [y]
          have hs : |s| = 1 := by
            simp only [s]
            split_ifs <;> norm_num
          rw [hyi, Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < δ / 2), hs, mul_one]
        · intro j _ hji
          have hyj : (y - x) j = 0 := by
            change y j - x j = 0
            simp [y, hji]
          rw [hyj]
          norm_num
        · exact fun hnot ↦ absurd (Finset.mem_univ i) hnot
      rw [hsum, Real.sqrt_sq (by linarith)]
      linarith
    have hy_le : |y i| ≤ boundM n α i.val * r ^ i.val := (mem_slabH_iff.mp (hball hy_dist)) i hi
    have hy_abs : |y i| = |x i| + δ / 2 := by
      have hyi : y i = x i + (δ / 2) * s := by simp [y]
      rw [hyi]
      by_cases hxi : 0 ≤ x i
      · have hs : s = 1 := by simp [s, hxi]
        rw [hs, mul_one, abs_of_nonneg hxi, abs_of_nonneg (by linarith)]
      · push Not at hxi
        have hs : s = -1 := by simp [s, not_le.mpr hxi]
        rw [hs, mul_neg_one, abs_of_neg hxi, abs_of_neg (by linarith)]
        ring
    linarith
  · intro hx
    let U : Set (EuclideanSpace ℝ (Fin n)) :=
      ⋂ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
        {y : EuclideanSpace ℝ (Fin n) | |y i| < boundM n α i.val * r ^ i.val}
    have hU_open : IsOpen U := isOpen_biInter_finset fun i _ ↦
      isOpen_Iio.preimage (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).abs
    have hU_sub : U ⊆ slabH n α r := fun y hy ↦ mem_slabH_iff.mpr fun i hi ↦
      le_of_lt ((Set.mem_iInter₂.mp hy) i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))
    have hxU : x ∈ U := Set.mem_iInter₂.mpr fun i hi ↦ hx i (Finset.mem_filter.mp hi).2
    exact interior_maximal hU_sub hU_open hxU

/-! ### Perturbation Bounds and Image Inclusion for `P^{(s)}` (`\label{le:P1Bound}`,
`\label{pr:fPsInOmega}`) -/

/-- Perturbation bound on the first coordinate `P^{(s)}_1` around `-1 / (α - 1)`
(`\label{le:P1Bound}`, `\label{eq:P1Bound}`). -/
lemma abs_firstCoord_vertexP_add_le {n : ℕ} {aL aR : Fin n → ℝ} {α β r ε : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ} (s : Fin n → Bool)
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hε : ε < 1) (hrm : r * (n - 1 : ℝ) ≤ ε) :
    |firstCoord (vertexP aL α r s) + 1 / (α - 1)| ≤
      (2 * (2 - ε) / ((α - 1) * (1 - ε) ^ 2)) * (r * (n - 1 : ℝ)) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, _, hr0, _, _, _⟩
  have hn0 : 0 < n := by omega
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have ht_pos : 0 < r * (n - 1 : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_pos hr0 (by linarith)
  have hε0 : 0 < ε := lt_of_lt_of_le ht_pos hrm
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε
  let I : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ 1 ≤ k.val)
  let tail : Fin n → ℝ := fun k ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j), aL j
  have hsplit :
      firstCoord (vertexP aL α r s) + 1 / (α - 1) =
        (1 / bcnfDelta aL + 1 / (α - 1)) -
          ∑ k ∈ I, (α ^ k.val)⁻¹ *
            ((if s k then 1 else -1) * boundM n α k.val * r ^ k.val +
              (1 / bcnfDelta aL) * tail k) := by
    rw [firstCoord_eq_apply _ hn0, vertexP_apply]
    simp only [↓reduceIte, I, tail]
    ring
  have htri :
      |firstCoord (vertexP aL α r s) + 1 / (α - 1)| ≤
        |1 / bcnfDelta aL + 1 / (α - 1)| +
        (∑ k ∈ I, (α ^ k.val)⁻¹ * (boundM n α k.val * r ^ k.val)) +
        (1 / |bcnfDelta aL|) * ∑ k ∈ I, (α ^ k.val)⁻¹ * |tail k| := by
    rw [hsplit]
    have hsum_le :
        |∑ k ∈ I, (α ^ k.val)⁻¹ *
            ((if s k then 1 else -1) * boundM n α k.val * r ^ k.val +
              (1 / bcnfDelta aL) * tail k)| ≤
          (∑ k ∈ I, (α ^ k.val)⁻¹ * (boundM n α k.val * r ^ k.val)) +
          (1 / |bcnfDelta aL|) * ∑ k ∈ I, (α ^ k.val)⁻¹ * |tail k| := by
      calc
        |∑ k ∈ I, (α ^ k.val)⁻¹ *
            ((if s k then 1 else -1) * boundM n α k.val * r ^ k.val +
              (1 / bcnfDelta aL) * tail k)|
          ≤ ∑ k ∈ I, |(α ^ k.val)⁻¹ *
              ((if s k then 1 else -1) * boundM n α k.val * r ^ k.val +
                (1 / bcnfDelta aL) * tail k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ I, ((α ^ k.val)⁻¹ * (boundM n α k.val * r ^ k.val) +
              (1 / |bcnfDelta aL|) * ((α ^ k.val)⁻¹ * |tail k|)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hαinv : 0 ≤ (α ^ k.val)⁻¹ := by positivity
            have hM0 : 0 ≤ boundM n α k.val := by rw [boundM_def]; positivity
            have hsgn : |(if s k then (1 : ℝ) else -1)| = 1 := by cases s k <;> norm_num
            have ht1 :
                |(if s k then (1 : ℝ) else -1) * boundM n α k.val * r ^ k.val| =
                  boundM n α k.val * r ^ k.val := by
              rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_nonneg hM0,
                abs_of_nonneg (pow_nonneg hr0.le k.val)]
            have ht2 : |(1 / bcnfDelta aL) * tail k| = (1 / |bcnfDelta aL|) * |tail k| := by
              rw [abs_mul, abs_div, abs_one]
            rw [abs_mul, abs_of_nonneg hαinv]
            have hadd := abs_add_le
              ((if s k then (1 : ℝ) else -1) * boundM n α k.val * r ^ k.val)
              ((1 / bcnfDelta aL) * tail k)
            rw [ht1, ht2] at hadd
            nlinarith
        _ = (∑ k ∈ I, (α ^ k.val)⁻¹ * (boundM n α k.val * r ^ k.val)) +
              (1 / |bcnfDelta aL|) * ∑ k ∈ I, (α ^ k.val)⁻¹ * |tail k| := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsub := abs_sub (1 / bcnfDelta aL + 1 / (α - 1))
      (∑ k ∈ I, (α ^ k.val)⁻¹ *
        ((if s k then 1 else -1) * boundM n α k.val * r ^ k.val +
          (1 / bcnfDelta aL) * tail k))
    linarith
  have hb1 := abs_inv_bcnfDelta_add_le h hε hrm
  have hb2 :
      ∑ k ∈ I, (α ^ k.val)⁻¹ * (boundM n α k.val * r ^ k.val) ≤
        (2 / ((α - 1) * (1 - ε))) * (r * (n - 1 : ℝ)) := by
    have hrew :
        ∑ k ∈ I, (α ^ k.val)⁻¹ * (boundM n α k.val * r ^ k.val) =
          (2 * α / (α - 1)) * ∑ k ∈ I, ((n - 1).choose k.val : ℝ) * (r / α) ^ k.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [boundM_def, div_pow, div_eq_mul_inv]
      ring
    rw [hrew]
    calc
      (2 * α / (α - 1)) * ∑ k ∈ I, ((n - 1).choose k.val : ℝ) * (r / α) ^ k.val
        ≤ (2 * α / (α - 1)) * (r * (n - 1 : ℝ) / (α * (1 - ε))) :=
          mul_le_mul_of_nonneg_left (sum_binom_div_alpha_le hn hα hr0.le hε hrm) (by positivity)
      _ = (2 / ((α - 1) * (1 - ε))) * (r * (n - 1 : ℝ)) := by
          have hαne : α ≠ 0 := hα0.ne'
          have hα1ne : α - 1 ≠ 0 := hα1.ne'
          have h1εne : 1 - ε ≠ 0 := h1ε_pos.ne'
          field_simp
  have hb3 : (1 / |bcnfDelta aL|) * ∑ k ∈ I, (α ^ k.val)⁻¹ * |tail k| ≤
      ((1 + ε) / ((α - 1) * (1 - ε))) * (r * (n - 1 : ℝ)) :=
    sum_aL_double_bound h hε hrm
  have hcoeff_le :
      (4 + ε) / ((α - 1) * (1 - ε)) ≤ 2 * (2 - ε) / ((α - 1) * (1 - ε) ^ 2) := by
    rw [div_le_div_iff₀ (mul_pos hα1 h1ε_pos) (mul_pos hα1 (sq_pos_of_pos h1ε_pos))]
    have hid :
        2 * (2 - ε) * ((α - 1) * (1 - ε)) - (4 + ε) * ((α - 1) * (1 - ε) ^ 2) =
          (α - 1) * (1 - ε) * (ε + ε ^ 2) := by ring
    have : 0 ≤ (α - 1) * (1 - ε) * (ε + ε ^ 2) := by positivity
    linarith
  have hsum_eq :
      (1 / ((α - 1) * (1 - ε))) * (r * (n - 1 : ℝ)) +
        (2 / ((α - 1) * (1 - ε))) * (r * (n - 1 : ℝ)) +
        ((1 + ε) / ((α - 1) * (1 - ε))) * (r * (n - 1 : ℝ)) =
        ((4 + ε) / ((α - 1) * (1 - ε))) * (r * (n - 1 : ℝ)) := by ring
  calc
    |firstCoord (vertexP aL α r s) + 1 / (α - 1)|
      ≤ ((4 + ε) / ((α - 1) * (1 - ε))) * (r * (n - 1 : ℝ)) := by linarith
    _ ≤ (2 * (2 - ε) / ((α - 1) * (1 - ε) ^ 2)) * (r * (n - 1 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcoeff_le ht_pos.le

private lemma abs_firstCoord_vertexP_add_le_tenth {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ} (s : Fin n → Bool)
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrm : r * (n - 1 : ℝ) ≤ 1 / 10) :
    |firstCoord (vertexP aL α r s) + 1 / (α - 1)| ≤ (38 / 81) * (1 / (α - 1)) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨_, hα, _, _, _, _, _⟩
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hP := abs_firstCoord_vertexP_add_le s h (by norm_num : (1 / 10 : ℝ) < 1) hrm
  have hcoeff :
      2 * (2 - (1 / 10 : ℝ)) / ((α - 1) * (1 - (1 / 10 : ℝ)) ^ 2) =
        (380 / 81) * (1 / (α - 1)) := by
    have hne : α - 1 ≠ 0 := hα1.ne'
    field_simp
    norm_num
  rw [hcoeff] at hP
  have hstep := mul_le_mul_of_nonneg_left hrm
    (by positivity : (0 : ℝ) ≤ (380 / 81) * (1 / (α - 1)))
  linarith

/-- When `r (n - 1) ≤ 1 / 10`, every vertex `P^{(s)}` satisfies `-2 / (α - 1) < P^{(s)}_1 < 0`
(`\label{eq:PinOmegaProof1}`). -/
lemma firstCoord_vertexP_bounds {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ} (s : Fin n → Bool)
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrm : r * (n - 1 : ℝ) ≤ 1 / 10) :
    -(2 / (α - 1)) < firstCoord (vertexP aL α r s) ∧
      firstCoord (vertexP aL α r s) < 0 := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨_, hα, _, _, _, _, _⟩
  have hα1_inv : 0 < 1 / (α - 1) := one_div_pos.mpr (sub_pos.mpr hα)
  have hP := abs_firstCoord_vertexP_add_le_tenth s h hrm
  have h2 : -(2 / (α - 1)) = -2 * (1 / (α - 1)) := by ring
  rcases abs_le.mp hP with ⟨hlow, hhigh⟩
  rw [h2]
  constructor <;> linarith

/-- Under `IsOneDirectionExpanding` and `r (n - 1) ≤ 1 / 10`, every vertex `P^{(s)}` lies in the
open left half-space and maps under `f` into `E ∩ int(H)` (`\label{pr:fPsInOmega}`). -/
theorem bcnfMap_vertexP_mem {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ} (s : Fin n → Bool)
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrm : r * (n - 1 : ℝ) ≤ 1 / 10) :
    firstCoord (vertexP aL α r s) < 0 ∧
      bcnfMap aL aR (vertexP aL α r s) ∈ stableHyperplaneE aL α ∩ interior (slabH n α r) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, _, hr0, _, hL, _⟩
  have hn0 : 0 < n := by omega
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hP1 := firstCoord_vertexP_bounds s h hrm
  refine ⟨hP1.2, ?_⟩
  rw [bcnfMap_of_firstCoord_le_zero aL aR hP1.2.le]
  refine ⟨bcnfLeft_mem_stableHyperplaneE hn0 (bcnfDelta_neg_of_left h).ne
      (bcnfCharPoly_eval_eq_zero_of_isSingleUnstable hL)
      (vertexP_mem_stableHyperplaneE s hn0 hα0.ne'), ?_⟩
  rw [mem_interior_slabH_iff]
  intro i hi
  have hi0 : i.val ≠ 0 := by omega
  have hcoord :
      bcnfLeft aL (vertexP aL α r s) i =
        -aL i * firstCoord (vertexP aL α r s) +
          if hnext : i.val + 1 < n then vertexP aL α r s ⟨i.val + 1, hnext⟩ else 0 := by
    rw [bcnfLeft_apply, matVec_bcnfMatrix_apply aL (vertexP aL α r s) hn0 i,
      firstCoord_eq_apply _ hn0, bcnfVec_apply]
    simp [hi0]
  rw [hcoord]
  by_cases hnext : i.val + 1 < n
  · simp only [hnext, ↓reduceDIte]
    have hP1_abs : |firstCoord (vertexP aL α r s)| ≤ (119 / 81) * (1 / (α - 1)) := by
      have hlow := (abs_le.mp (abs_firstCoord_vertexP_add_le_tenth s h hrm)).1
      rw [abs_of_neg hP1.2]
      linarith
    have hterm_r := nat_sub_mul_r_div_succ_le hn hr0 hrm hi
    have haL_le : |aL i| ≤ ((n - 1).choose i.val : ℝ) * (α * (21 / 20)) * r ^ i.val := by
      have h1 :
          ((n - 1).choose i.val : ℝ) *
              (α + ((n - 1 - i.val : ℕ) : ℝ) * r / ((i.val + 1 : ℕ) : ℝ)) ≤
            ((n - 1).choose i.val : ℝ) * (α * (21 / 20)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      exact (aL_mid_bound h i).trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0.le i.val))
    have hPnext_le :
        |vertexP aL α r s ⟨i.val + 1, hnext⟩| ≤
          (α / (α - 1)) * ((n - 1).choose i.val : ℝ) * r ^ i.val * (1 / 10) := by
      rw [vertexP_abs_coord s hα hr0.le (by simp), boundM_def, choose_succ_div i, pow_succ]
      have heq :
          (2 * α / (α - 1)) *
              (((n - 1).choose i.val : ℝ) * ((n - 1 - i.val : ℕ) : ℝ) /
                ((i.val + 1 : ℕ) : ℝ)) * (r ^ i.val * r) =
            (α / (α - 1)) * ((n - 1).choose i.val : ℝ) * r ^ i.val *
              (2 * (((n - 1 - i.val : ℕ) : ℝ) * r / ((i.val + 1 : ℕ) : ℝ))) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hterm1_le :
        |aL i| * |firstCoord (vertexP aL α r s)| ≤
          (α / (α - 1)) * ((n - 1).choose i.val : ℝ) * r ^ i.val *
            ((21 / 20) * (119 / 81)) := by
      calc
        |aL i| * |firstCoord (vertexP aL α r s)|
          ≤ (((n - 1).choose i.val : ℝ) * (α * (21 / 20)) * r ^ i.val) *
              ((119 / 81) * (1 / (α - 1))) :=
            mul_le_mul haL_le hP1_abs (abs_nonneg _) (by positivity)
        _ = (α / (α - 1)) * ((n - 1).choose i.val : ℝ) * r ^ i.val *
              ((21 / 20) * (119 / 81)) := by ring
    have hbase_pos : 0 < (α / (α - 1)) * ((n - 1).choose i.val : ℝ) * r ^ i.val := by
      have hch := choose_pos_of_fin i
      positivity
    calc
      |-aL i * firstCoord (vertexP aL α r s) + vertexP aL α r s ⟨i.val + 1, hnext⟩|
        ≤ |-aL i * firstCoord (vertexP aL α r s)| + |vertexP aL α r s ⟨i.val + 1, hnext⟩| :=
          abs_add_le _ _
      _ = |aL i| * |firstCoord (vertexP aL α r s)| + |vertexP aL α r s ⟨i.val + 1, hnext⟩| := by
          rw [abs_mul, abs_neg]
      _ ≤ (α / (α - 1)) * ((n - 1).choose i.val : ℝ) * r ^ i.val *
            ((21 / 20) * (119 / 81) + 1 / 10) := by linarith
      _ < (α / (α - 1)) * ((n - 1).choose i.val : ℝ) * r ^ i.val * 2 :=
          mul_lt_mul_of_pos_left (by norm_num) hbase_pos
      _ = boundM n α i.val * r ^ i.val := by rw [boundM_def]; ring
  · simp only [hnext, ↓reduceDIte, add_zero, abs_mul, abs_neg]
    have hlast : i.val = n - 1 := by
      have := i.isLt
      omega
    have hP1_lt : |firstCoord (vertexP aL α r s)| < 2 / (α - 1) := by
      rw [abs_of_neg hP1.2]
      linarith
    calc
      |aL i| * |firstCoord (vertexP aL α r s)|
        ≤ (α * r ^ (n - 1)) * |firstCoord (vertexP aL α r s)| :=
          mul_le_mul_of_nonneg_right (aL_last_bound h i hlast) (abs_nonneg _)
      _ < (α * r ^ (n - 1)) * (2 / (α - 1)) :=
          mul_lt_mul_of_pos_left hP1_lt (by positivity)
      _ = boundM n α i.val * r ^ i.val := by
          rw [hlast, boundM_def, Nat.choose_self]
          simp
          ring

/-! ### Perturbation Bounds and Image Inclusion for `C` (`\label{le:C1Bounds}`,
`\label{pr:fCInOmega}`) -/

/-- Perturbation bound on `C_1` around `α / ((α - 1) β)` under the sharp threshold `ε < 1 / 3`
(`\label{le:C1Bounds}`, `\label{eq:C1Bound}`). -/
lemma abs_vertexC1_sub_le {n : ℕ} {aL aR : Fin n → ℝ} {α β r ε : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hε : ε < 1 / 3) (hrm : r * (n - 1 : ℝ) ≤ ε) :
    |vertexC1 aL aR α - α / ((α - 1) * β)| ≤
      ((2 * α + 2 + ε) / ((1 - 3 * ε) * (α - 1) * β)) * (r * (n - 1 : ℝ)) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨_, hα, hβ, _, _, _, _⟩
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ0 : 0 < β := by linarith
  have hε1 : ε < 1 := by linarith
  have h1ε_pos : 0 < 1 - ε := by linarith
  have h13_pos : 0 < 1 - 3 * ε := by linarith
  set T : ℝ := ∑ i : Fin n, (α ^ i.val)⁻¹ * aR i
  set S : ℝ :=
    (1 / bcnfDelta aL) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
        (α ^ i.val)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aL j
  have hT_pos : 0 < T := sum_aR_weighted_pos h hε hrm
  have hrearr :
      vertexC1 aL aR α - α / ((α - 1) * β) =
        (α / (α - 1)) * (1 / T - 1 / β) -
          (1 / T) * (1 / bcnfDelta aL + 1 / (α - 1)) + S / T := by
    rw [vertexC1_def]
    change (1 - 1 / bcnfDelta aL + S) / T - α / ((α - 1) * β) = _
    have hTne : T ≠ 0 := hT_pos.ne'
    have hα1ne : α - 1 ≠ 0 := hα1.ne'
    have hβne : β ≠ 0 := hβ0.ne'
    field_simp
    ring
  have htri :
      |vertexC1 aL aR α - α / ((α - 1) * β)| ≤
        (α / (α - 1)) * |1 / T - 1 / β| +
          (1 / |T|) * (|1 / bcnfDelta aL + 1 / (α - 1)| + |S|) := by
    rw [hrearr]
    have h1 := abs_add_le
      ((α / (α - 1)) * (1 / T - 1 / β) - (1 / T) * (1 / bcnfDelta aL + 1 / (α - 1))) (S / T)
    have h2 := abs_sub
      ((α / (α - 1)) * (1 / T - 1 / β)) ((1 / T) * (1 / bcnfDelta aL + 1 / (α - 1)))
    have ht1 : |(α / (α - 1)) * (1 / T - 1 / β)| = (α / (α - 1)) * |1 / T - 1 / β| := by
      rw [abs_mul, abs_of_pos (div_pos hα0 hα1)]
    have ht2 : |(1 / T) * (1 / bcnfDelta aL + 1 / (α - 1))| =
        (1 / |T|) * |1 / bcnfDelta aL + 1 / (α - 1)| := by
      rw [abs_mul, abs_div, abs_one]
    have ht3 : |S / T| = (1 / |T|) * |S| := by rw [abs_div]; ring
    linarith
  have hS_le : |S| ≤ ((1 + ε) / ((α - 1) * (1 - ε))) * (r * (n - 1 : ℝ)) := by
    have hS_tri :
        |S| ≤ (1 / |bcnfDelta aL|) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
            (α ^ i.val)⁻¹ * |∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aL j| := by
      simp only [S, abs_mul, abs_div, abs_one]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        |∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
            (α ^ i.val)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aL j|
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
              |(α ^ i.val)⁻¹ * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aL j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 1 ≤ i.val),
              (α ^ i.val)⁻¹ * |∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ j), aL j| :=
            Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (by positivity)]
    exact hS_tri.trans (sum_aL_double_bound h hε1 hrm)
  have hpart1 :
      (α / (α - 1)) * |1 / T - 1 / β| ≤
        (α / (α - 1)) * ((2 / (β * (1 - 3 * ε))) * (r * (n - 1 : ℝ))) :=
    mul_le_mul_of_nonneg_left (abs_inv_sum_aR_weighted_sub_inv_beta_le h hε hrm) (by positivity)
  have hpart2 :
      (1 / |T|) * (|1 / bcnfDelta aL + 1 / (α - 1)| + |S|) ≤
        ((1 - ε) / (β * (1 - 3 * ε))) *
          ((1 / ((α - 1) * (1 - ε))) * (r * (n - 1 : ℝ)) +
            ((1 + ε) / ((α - 1) * (1 - ε))) * (r * (n - 1 : ℝ))) :=
    mul_le_mul (inv_abs_sum_aR_weighted_le h hε hrm)
      (add_le_add (abs_inv_bcnfDelta_add_le h hε1 hrm) hS_le) (by positivity) (by positivity)
  have hcomb :
      (α / (α - 1)) * ((2 / (β * (1 - 3 * ε))) * (r * (n - 1 : ℝ))) +
        ((1 - ε) / (β * (1 - 3 * ε))) *
          ((1 / ((α - 1) * (1 - ε))) * (r * (n - 1 : ℝ)) +
            ((1 + ε) / ((α - 1) * (1 - ε))) * (r * (n - 1 : ℝ))) =
        ((2 * α + 2 + ε) / ((1 - 3 * ε) * (α - 1) * β)) * (r * (n - 1 : ℝ)) := by
    have hα1ne : α - 1 ≠ 0 := hα1.ne'
    have hβne : β ≠ 0 := hβ0.ne'
    have h1εne : 1 - ε ≠ 0 := h1ε_pos.ne'
    have h13ne : 1 - 3 * ε ≠ 0 := h13_pos.ne'
    field_simp
    ring
  linarith

/-- Concrete 2D counterexample showing that the `C_1` perturbation bound `\label{eq:C1Bound}`
fails when `1 / 3 < ε < 1` (here at `ε = 1 / 2`, where both denominators are nonzero and the
right-hand side is strictly negative). -/
theorem counterexample_C1Bounds :
    ∃ (n : ℕ) (aL aR : Fin n → ℝ) (α β r ε : ℝ) (lamL lamR : Fin (n - 1) → ℂ),
      IsOneDirectionExpanding aL aR α β r lamL lamR ∧
      0 < ε ∧ ε < 1 ∧ r * (n - 1 : ℝ) ≤ ε ∧
      ∑ i : Fin n, (α ^ i.val)⁻¹ * aR i ≠ 0 ∧
      (1 - 3 * ε) * (α - 1) * β ≠ 0 ∧
      ((2 * α + 2 + ε) / ((1 - 3 * ε) * (α - 1) * β)) * (r * (n - 1 : ℝ)) <
        |vertexC1 aL aR α - α / ((α - 1) * β)| := by
  refine ⟨2, ![-2, 0], ![2, 0], 2, 2, 1 / 2, 1 / 2, ![0], ![0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isOneDirectionExpanding_def]
    refine ⟨le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · rw [isSingleUnstableEigenvalue_def, charpoly_bcnfMatrix_complex, bcnfCharPoly_def]
      refine ⟨?_, fun j ↦ by fin_cases j; norm_num⟩
      simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.reduceSub,
        Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, map_zero, zero_mul, add_zero,
        Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
        Polynomial.map_C, Fin.prod_univ_one, sub_zero]
      change X ^ 2 + C ((-2 : ℝ) : ℂ) * X = (X - C (2 : ℂ)) * X
      push_cast
      rw [map_neg]
      ring
    · rw [isSingleUnstableEigenvalue_def, charpoly_bcnfMatrix_complex, bcnfCharPoly_def]
      refine ⟨?_, fun j ↦ by fin_cases j; norm_num⟩
      simp only [Fin.sum_univ_two, Fin.isValue, Fin.val_zero, Fin.val_one, Nat.reduceSub,
        Matrix.cons_val_zero, Matrix.cons_val_one, pow_one, map_zero, zero_mul, add_zero,
        Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
        Polynomial.map_C, Fin.prod_univ_one, sub_zero]
      change X ^ 2 + C ((2 : ℝ) : ℂ) * X = (X - C ((-2 : ℝ) : ℂ)) * X
      push_cast
      rw [map_neg]
      ring
  · norm_num
  · norm_num
  · norm_num
  · simp [Fin.sum_univ_two]
  · norm_num
  · calc
      ((2 * (2 : ℝ) + 2 + 1 / 2) / ((1 - 3 * (1 / 2)) * (2 - 1) * 2)) *
          ((1 / 2) * (2 - 1 : ℝ))
        < 0 := by norm_num
      _ ≤ |vertexC1 ![-2, 0] ![2, 0] 2 - 2 / ((2 - 1) * 2)| := abs_nonneg _

private lemma abs_vertexC1_sub_le_tenth {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrm : r * (n - 1 : ℝ) ≤ 1 / 10) :
    |vertexC1 aL aR α - α / ((α - 1) * β)| ≤ (2 * α / 7 + 3 / 10) / ((α - 1) * β) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨_, hα, hβ, _, _, _, _⟩
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ0 : 0 < β := by linarith
  have hC := abs_vertexC1_sub_le h (by norm_num : (1 / 10 : ℝ) < 1 / 3) hrm
  have hmul := mul_le_mul_of_nonneg_left hrm
    (by positivity : (0 : ℝ) ≤ (2 * α + 2 + 1 / 10) / ((1 - 3 * (1 / 10)) * (α - 1) * β))
  have hid :
      ((2 * α + 2 + 1 / 10) / ((1 - 3 * (1 / 10)) * (α - 1) * β)) * (1 / 10) =
        (2 * α / 7 + 3 / 10) / ((α - 1) * β) := by
    have hα1ne : α - 1 ≠ 0 := hα1.ne'
    have hβne : β ≠ 0 := hβ0.ne'
    field_simp
    ring
  linarith

private lemma abs_vertexC1_sub_le_weaker {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrm : r * (n - 1 : ℝ) ≤ 1 / 10) :
    |vertexC1 aL aR α - α / ((α - 1) * β)| ≤ (41 / 70) * (α / ((α - 1) * β)) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨_, hα, hβ, _, _, _, _⟩
  have hden : 0 < (α - 1) * β := mul_pos (sub_pos.mpr hα) (by linarith)
  have hC := abs_vertexC1_sub_le_tenth h hrm
  have hle : (2 * α / 7 + 3 / 10) / ((α - 1) * β) ≤ ((41 / 70) * α) / ((α - 1) * β) :=
    div_le_div_of_nonneg_right (by linarith) hden.le
  have heq : ((41 / 70) * α) / ((α - 1) * β) = (41 / 70) * (α / ((α - 1) * β)) := by ring
  linarith

/-- When `r (n - 1) ≤ 1 / 10`, the apex coordinate `C_1` is strictly positive
(`\label{pr:fCInOmega}`). -/
lemma vertexC1_pos {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrm : r * (n - 1 : ℝ) ≤ 1 / 10) :
    0 < vertexC1 aL aR α := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨_, hα, hβ, _, _, _, _⟩
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ0 : 0 < β := by linarith
  have hlow := (abs_le.mp (abs_vertexC1_sub_le_weaker h hrm)).1
  have hpos : 0 < α / ((α - 1) * β) := by positivity
  linarith

/-- Under `IsOneDirectionExpanding` and `r (n - 1) ≤ 1 / 10`, the apex vertex `C` lies in the
open right half-space and maps under `f` into `E ∩ int(H)` (`\label{pr:fCInOmega}`). -/
theorem bcnfMap_vertexC_mem {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrm : r * (n - 1 : ℝ) ≤ 1 / 10) :
    0 < vertexC1 aL aR α ∧
      bcnfMap aL aR (vertexC aL aR α) ∈ stableHyperplaneE aL α ∩ interior (slabH n α r) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, hβ, hr0, _, _, _⟩
  have hn0 : 0 < n := by omega
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ0 : 0 < β := by linarith
  have hC1_pos := vertexC1_pos h hrm
  refine ⟨hC1_pos, ?_⟩
  have hC1_fc : firstCoord (vertexC aL aR α) = vertexC1 aL aR α := by
    rw [firstCoord_eq_apply _ hn0, vertexC_apply]
    simp
  rw [bcnfMap_of_firstCoord_nonneg aL aR (by linarith)]
  refine ⟨bcnfRight_vertexC_mem_stableHyperplaneE hn0 hα0.ne'
      (sum_aR_weighted_pos h (by norm_num : (1 / 10 : ℝ) < 1 / 3) hrm).ne', ?_⟩
  rw [mem_interior_slabH_iff]
  intro i hi
  have hi0 : i.val ≠ 0 := by omega
  have hcoord : bcnfRight aR (vertexC aL aR α) i = -aR i * vertexC1 aL aR α := by
    rw [bcnfRight_apply, matVec_bcnfMatrix_apply aR (vertexC aL aR α) hn0 i, bcnfVec_apply]
    simp [hi0]
  have hC1_up : vertexC1 aL aR α ≤ (111 / 70) * (α / ((α - 1) * β)) := by
    have hhi := (abs_le.mp (abs_vertexC1_sub_le_weaker h hrm)).2
    linarith
  rw [hcoord, abs_mul, abs_neg, abs_of_pos hC1_pos]
  by_cases hnext : i.val + 1 < n
  · have hterm_r := nat_sub_mul_r_div_succ_le hn hr0 hrm hi
    have haR_le : |aR i| ≤ ((n - 1).choose i.val : ℝ) * (β * (21 / 20)) * r ^ i.val := by
      have h1 :
          ((n - 1).choose i.val : ℝ) *
              (β + ((n - 1 - i.val : ℕ) : ℝ) * r / ((i.val + 1 : ℕ) : ℝ)) ≤
            ((n - 1).choose i.val : ℝ) * (β * (21 / 20)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      exact (aR_mid_bound h i).trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0.le i.val))
    have hbase_pos : 0 < (α / (α - 1)) * ((n - 1).choose i.val : ℝ) * r ^ i.val := by
      have hch := choose_pos_of_fin i
      positivity
    calc
      |aR i| * vertexC1 aL aR α
        ≤ (((n - 1).choose i.val : ℝ) * (β * (21 / 20)) * r ^ i.val) *
            ((111 / 70) * (α / ((α - 1) * β))) :=
          mul_le_mul haR_le hC1_up hC1_pos.le (by positivity)
      _ = (α / (α - 1)) * ((n - 1).choose i.val : ℝ) * r ^ i.val * (333 / 200) := by
          have hβne : β ≠ 0 := hβ0.ne'
          have hα1ne : α - 1 ≠ 0 := hα1.ne'
          field_simp
          ring
      _ < (α / (α - 1)) * ((n - 1).choose i.val : ℝ) * r ^ i.val * 2 :=
          mul_lt_mul_of_pos_left (by norm_num) hbase_pos
      _ = boundM n α i.val * r ^ i.val := by rw [boundM_def]; ring
  · have hlast : i.val = n - 1 := by
      have := i.isLt
      omega
    have hbase_pos : 0 < (α / (α - 1)) * r ^ (n - 1) := by positivity
    calc
      |aR i| * vertexC1 aL aR α
        ≤ (β * r ^ (n - 1)) * ((111 / 70) * (α / ((α - 1) * β))) :=
          mul_le_mul (aR_last_bound h i hlast) hC1_up hC1_pos.le (by positivity)
      _ = (α / (α - 1)) * r ^ (n - 1) * (111 / 70) := by
          have hβne : β ≠ 0 := hβ0.ne'
          have hα1ne : α - 1 ≠ 0 := hα1.ne'
          field_simp
      _ < (α / (α - 1)) * r ^ (n - 1) * 2 := mul_lt_mul_of_pos_left (by norm_num) hbase_pos
      _ = boundM n α i.val * r ^ i.val := by
          rw [hlast, boundM_def, Nat.choose_self]
          simp
          ring

/-! ### Coordinate Formula and Geometric Bounds for `Q^{(s)}` (`\label{eq:fQ}`,
`\label{le:gQs1}`–`\label{le:QsPart3}`) -/

/-- Coordinatewise formula for `f(Q^{(s)})` (`\label{eq:fQ}`). -/
lemma bcnfMap_intersectionQ_apply {n : ℕ} (aL aR : Fin n → ℝ) (α r : ℝ)
    (s : Fin n → Bool) (hn : 0 < n) (i : Fin n) :
    bcnfMap aL aR (intersectionQ aL aR α r s) i =
      (if h : i.val + 1 < n then
        (vertexC1 aL aR α / (vertexC1 aL aR α - firstCoord (vertexP aL α r s))) *
          vertexP aL α r s ⟨i.val + 1, h⟩
      else 0) +
      if i.val = 0 then 1 else 0 := by
  have hQ0 : firstCoord (intersectionQ aL aR α r s) = 0 := by
    rw [firstCoord_eq_apply _ hn, intersectionQ_apply]
    simp
  rw [bcnfMap_of_firstCoord_le_zero aL aR hQ0.le, bcnfLeft_apply,
    matVec_bcnfMatrix_apply aL (intersectionQ aL aR α r s) hn i, bcnfVec_apply]
  have hQ0' : intersectionQ aL aR α r s ⟨0, hn⟩ = 0 := by simp
  rw [hQ0', mul_zero, zero_add]
  congr 1
  split_ifs with hnext
  · simp
  · rfl

/-- Elementary consequences of the smallness condition `r (n - 1) < (1 / 10) (1 / α + 1 / β - 1)`
(`\label{eq:rC}`). -/
lemma r_mul_pred_lt_one_tenth_of_rC {n : ℕ} {α β r : ℝ}
    (hn : 2 ≤ n) (hα : 1 < α) (hβ : 1 < β) (hr : 0 < r)
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    r * (n - 1 : ℝ) < 1 / 10 ∧
      r * (n - 1 : ℝ) < 1 / (10 * α) ∧
      r * (n - 1 : ℝ) < 1 / (10 * β) ∧
      0 < 1 / α + 1 / β - 1 := by
  have hinvα : 1 / α < 1 := (div_lt_one (by linarith)).mpr hα
  have hinvβ : 1 / β < 1 := (div_lt_one (by linarith)).mpr hβ
  have ht_pos : 0 < r * (n - 1 : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_pos hr (by linarith)
  refine ⟨by linarith, ?_, ?_, by linarith⟩
  · have : (1 / 10) * (1 / α) = 1 / (10 * α) := by ring
    linarith
  · have : (1 / 10) * (1 / β) = 1 / (10 * β) := by ring
    linarith

/-- Each image `f(Q^{(s)})` lies strictly in the right half-space `x_1 > 0`
(`\label{le:gQs1}`). -/
lemma firstCoord_bcnfMap_intersectionQ_pos {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ} (s : Fin n → Bool)
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrA : r * (n - 1 : ℝ) < (3 / 7) * (1 - 1 / α))
    (hrm : r * (n - 1 : ℝ) ≤ 1 / 10) :
    0 < firstCoord (bcnfMap aL aR (intersectionQ aL aR α r s)) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, _, hr0, _, _, _⟩
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := by omega
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hP1 := (firstCoord_vertexP_bounds s h hrm).2
  have hC1 := vertexC1_pos h hrm
  have hden_pos : 0 < vertexC1 aL aR α - firstCoord (vertexP aL α r s) := by linarith
  have hfrac_pos : 0 < vertexC1 aL aR α / (vertexC1 aL aR α - firstCoord (vertexP aL α r s)) :=
    div_pos hC1 hden_pos
  have hfrac_lt : vertexC1 aL aR α / (vertexC1 aL aR α - firstCoord (vertexP aL α r s)) < 1 :=
    (div_lt_one hden_pos).mpr (by linarith)
  have hP2_abs :
      |vertexP aL α r s ⟨1, hn1⟩| = (2 * α / (α - 1)) * (r * (n - 1 : ℝ)) := by
    rw [vertexP_abs_coord s hα hr0.le (by simp), boundM_def, Nat.choose_one_right,
      nat_sub_one_cast hn, pow_one]
    ring
  have hP2_pos : 0 < |vertexP aL α r s ⟨1, hn1⟩| := by
    rw [hP2_abs]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : 0 < r * (n - 1 : ℝ) := mul_pos hr0 (by linarith)
    positivity
  have hbound : (2 * α / (α - 1)) * (r * (n - 1 : ℝ)) < 6 / 7 := by
    have hmul := mul_lt_mul_of_pos_left hrA (by positivity : 0 < 2 * α / (α - 1))
    have heq : (2 * α / (α - 1)) * ((3 / 7) * (1 - 1 / α)) = 6 / 7 := by
      have hαne : α ≠ 0 := hα0.ne'
      have hα1ne : α - 1 ≠ 0 := hα1.ne'
      field_simp
      ring
    linarith
  have hprod_lt :
      |(vertexC1 aL aR α / (vertexC1 aL aR α - firstCoord (vertexP aL α r s))) *
          vertexP aL α r s ⟨1, hn1⟩| < 6 / 7 := by
    rw [abs_mul, abs_of_pos hfrac_pos]
    calc
      (vertexC1 aL aR α / (vertexC1 aL aR α - firstCoord (vertexP aL α r s))) *
          |vertexP aL α r s ⟨1, hn1⟩|
        < 1 * |vertexP aL α r s ⟨1, hn1⟩| := mul_lt_mul_of_pos_right hfrac_lt hP2_pos
      _ = (2 * α / (α - 1)) * (r * (n - 1 : ℝ)) := by rw [one_mul, hP2_abs]
      _ < 6 / 7 := hbound
  rw [firstCoord_eq_apply _ hn0, bcnfMap_intersectionQ_apply aL aR α r s hn0 ⟨0, hn0⟩]
  simp only [Nat.zero_add, hn1, ↓reduceDIte, ↓reduceIte]
  linarith [(abs_lt.mp hprod_lt).1]

/-- Lower bound `1 - 1 / C_1 > 2 β φ / 3`, where `φ = 1 / α + 1 / β - 1`
(`\label{le:QsPart1}`, `\label{eq:Qspart1}`, `\label{eq:phi}`). -/
lemma one_sub_inv_vertexC1_gt {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    (2 * β * (1 / α + 1 / β - 1)) / 3 < 1 - 1 / vertexC1 aL aR α := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, hβ, hr0, _, _, _⟩
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ0 : 0 < β := by linarith
  rcases r_mul_pred_lt_one_tenth_of_rC hn hα hβ hr0 hrC with ⟨hrm_lt, _, _, hφ_pos⟩
  have hrm : r * (n - 1 : ℝ) ≤ 1 / 10 := hrm_lt.le
  set φ : ℝ := 1 / α + 1 / β - 1
  have hC1_lb :
      (α / ((α - 1) * β)) *
          (1 - ((2 * α + 21 / 10) / ((7 / 10) * α)) * (r * (n - 1 : ℝ))) ≤
        vertexC1 aL aR α := by
    have hlow := (abs_le.mp (abs_vertexC1_sub_le h (by norm_num : (1 / 10 : ℝ) < 1 / 3) hrm)).1
    have hrew :
        (α / ((α - 1) * β)) *
            (1 - ((2 * α + 21 / 10) / ((7 / 10) * α)) * (r * (n - 1 : ℝ))) =
          α / ((α - 1) * β) -
            ((2 * α + 2 + 1 / 10) / ((1 - 3 * (1 / 10)) * (α - 1) * β)) *
              (r * (n - 1 : ℝ)) := by
      have hαne : α ≠ 0 := hα0.ne'
      have hα1ne : α - 1 ≠ 0 := hα1.ne'
      have hβne : β ≠ 0 := hβ0.ne'
      field_simp
      ring
    linarith
  have hβφ_id : 1 - β * φ = β * (α - 1) / α := by
    simp only [φ]
    have hαne : α ≠ 0 := hα0.ne'
    have hβne : β ≠ 0 := hβ0.ne'
    field_simp
    ring
  have hden_pos : 0 < 3 - 2 * β * φ := by
    have : 0 < β * (α - 1) / α := by positivity
    linarith
  have h2_lt : 2 + 1 / β - 2 / α < (7 * α) / (2 * α + 21 / 10) := by
    have h2α_pos : 0 < 2 * α + 21 / 10 := by linarith
    have hquad : 0 < α ^ 2 - (23 / 10) * α + 21 / 5 := by nlinarith [sq_nonneg (α - 23 / 20)]
    have h3_lt : 3 - 2 / α < (7 * α) / (2 * α + 21 / 10) := by
      rw [show 3 - 2 / α = (3 * α - 2) / α by field_simp, div_lt_div_iff₀ hα0 h2α_pos]
      linarith
    have hinvβ : 1 / β < 1 := (div_lt_one hβ0).mpr hβ
    linarith
  have hε_lt :
      (1 / 10 : ℝ) <
        ((7 / 10) * α * β) / ((2 * α + 21 / 10) * (3 - 2 * β * φ)) := by
    have h2α_pos : 0 < 2 * α + 21 / 10 := by linarith
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 10) (mul_pos h2α_pos hden_pos)]
    have hrel : (3 - 2 * β * φ) / β = 2 + 1 / β - 2 / α := by
      simp only [φ]
      have hαne : α ≠ 0 := hα0.ne'
      have hβne : β ≠ 0 := hβ0.ne'
      field_simp
      ring
    have hmul := mul_lt_mul_of_pos_right ((lt_div_iff₀ h2α_pos).mp (hrel ▸ h2_lt)) hβ0
    have hcancel : (3 - 2 * β * φ) / β * (2 * α + 21 / 10) * β =
        (3 - 2 * β * φ) * (2 * α + 21 / 10) := by
      have hβne : β ≠ 0 := hβ0.ne'
      field_simp
    linarith
  have hr_lt :
      r * (n - 1 : ℝ) <
        ((7 / 10) * α * β * φ) / ((2 * α + 21 / 10) * (3 - 2 * β * φ)) := by
    calc
      r * (n - 1 : ℝ) < (1 / 10) * φ := hrC
      _ < (((7 / 10) * α * β) / ((2 * α + 21 / 10) * (3 - 2 * β * φ))) * φ :=
          mul_lt_mul_of_pos_right hε_lt hφ_pos
      _ = ((7 / 10) * α * β * φ) / ((2 * α + 21 / 10) * (3 - 2 * β * φ)) := by ring
  have hC1_gt : 3 / (3 - 2 * β * φ) < vertexC1 aL aR α := by
    have hmul :
        ((2 * α + 21 / 10) / ((7 / 10) * α)) * (r * (n - 1 : ℝ)) <
          (β * φ) / (3 - 2 * β * φ) := by
      calc
        ((2 * α + 21 / 10) / ((7 / 10) * α)) * (r * (n - 1 : ℝ))
          < ((2 * α + 21 / 10) / ((7 / 10) * α)) *
              (((7 / 10) * α * β * φ) / ((2 * α + 21 / 10) * (3 - 2 * β * φ))) :=
            mul_lt_mul_of_pos_left hr_lt (by positivity)
        _ = (β * φ) / (3 - 2 * β * φ) := by
            have hαne : α ≠ 0 := hα0.ne'
            have h2αne : 2 * α + 21 / 10 ≠ 0 := by linarith
            have hdenne : 3 - 2 * β * φ ≠ 0 := hden_pos.ne'
            field_simp
    have hfactor :
        (α / ((α - 1) * β)) * (1 - (β * φ) / (3 - 2 * β * φ)) = 3 / (3 - 2 * β * φ) := by
      have h1 : 1 - (β * φ) / (3 - 2 * β * φ) = 3 * (1 - β * φ) / (3 - 2 * β * φ) := by
        have hdenne : 3 - 2 * β * φ ≠ 0 := hden_pos.ne'
        rw [eq_div_iff hdenne, sub_mul, div_mul_cancel₀ _ hdenne]
        ring
      rw [h1, hβφ_id]
      have hαne : α ≠ 0 := hα0.ne'
      have hα1ne : α - 1 ≠ 0 := hα1.ne'
      have hβne : β ≠ 0 := hβ0.ne'
      have hdenne : 3 - 2 * β * φ ≠ 0 := hden_pos.ne'
      field_simp
    have hstrict := mul_lt_mul_of_pos_left (by linarith :
      1 - (β * φ) / (3 - 2 * β * φ) <
        1 - ((2 * α + 21 / 10) / ((7 / 10) * α)) * (r * (n - 1 : ℝ)))
      (by positivity : 0 < α / ((α - 1) * β))
    linarith
  have hinv_lt : 1 / vertexC1 aL aR α < (3 - 2 * β * φ) / 3 := by
    simpa [one_div_div] using one_div_lt_one_div_of_lt (div_pos (by norm_num) hden_pos) hC1_gt
  linarith

/-- Under `IsOneDirectionExpanding` and `\label{eq:rC}`, the apex coordinate satisfies
`1 < C_1`. -/
lemma one_lt_vertexC1 {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ}
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    1 < vertexC1 aL aR α := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, hβ, hr0, _, _, _⟩
  rcases r_mul_pred_lt_one_tenth_of_rC hn hα hβ hr0 hrC with ⟨hrm_lt, _, _, hφ_pos⟩
  have hC1_pos := vertexC1_pos h hrm_lt.le
  have hgt := one_sub_inv_vertexC1_gt h hrC
  have hβ0 : 0 < β := by linarith
  have hinv_lt : 1 / vertexC1 aL aR α < 1 := by
    have : 0 < (2 * β * (1 / α + 1 / β - 1)) / 3 := by positivity
    linarith
  exact (div_lt_one hC1_pos).mp hinv_lt

private lemma vertexC1_sub_vertexP_bounds_UV {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ} (s : Fin n → Bool)
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrm : r * (n - 1 : ℝ) ≤ 1 / 10) :
    (5 * α / 7 + 43 * β / 81 - 3 / 10) / ((α - 1) * β) ≤
        vertexC1 aL aR α - firstCoord (vertexP aL α r s) ∧
      vertexC1 aL aR α - firstCoord (vertexP aL α r s) ≤
        (9 * α / 7 + 119 * β / 81 + 3 / 10) / ((α - 1) * β) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨_, hα, hβ, _, _, _, _⟩
  have hα1ne : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
  have hβne : β ≠ 0 := (by linarith : 0 < β).ne'
  rcases abs_le.mp (abs_vertexC1_sub_le_tenth h hrm) with ⟨hC_low, hC_hi⟩
  rcases abs_le.mp (abs_firstCoord_vertexP_add_le_tenth s h hrm) with ⟨hP_low, hP_hi⟩
  have h1 :
      α / ((α - 1) * β) - (2 * α / 7 + 3 / 10) / ((α - 1) * β) +
          (1 / (α - 1) - (38 / 81) * (1 / (α - 1))) =
        (5 * α / 7 + 43 * β / 81 - 3 / 10) / ((α - 1) * β) := by
    field_simp
    ring
  have h2 :
      α / ((α - 1) * β) + (2 * α / 7 + 3 / 10) / ((α - 1) * β) +
          (1 / (α - 1) + (38 / 81) * (1 / (α - 1))) =
        (9 * α / 7 + 119 * β / 81 + 3 / 10) / ((α - 1) * β) := by
    field_simp
    ring
  constructor <;> linarith

/-- Upper bound `|P^{(s)}_2| / (C_1 - P^{(s)}_1) < β φ / 3`, where `φ = 1 / α + 1 / β - 1`
(`\label{le:QsPart2}`, `\label{eq:Qspart2}`). -/
lemma abs_vertexP_second_div_lt {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ} (s : Fin n → Bool)
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    |vertexP aL α r s ⟨1, one_lt_of_isOneDirectionExpanding h⟩| /
        (vertexC1 aL aR α - firstCoord (vertexP aL α r s)) <
      (β * (1 / α + 1 / β - 1)) / 3 := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, hβ, hr0, _, _, _⟩
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ0 : 0 < β := by linarith
  rcases r_mul_pred_lt_one_tenth_of_rC hn hα hβ hr0 hrC with ⟨hrm_lt, _, _, hφ_pos⟩
  set U : ℝ := (5 * α / 7 + 43 * β / 81 - 3 / 10) / ((α - 1) * β)
  have hU_pos : 0 < U := div_pos (by linarith) (mul_pos hα1 hβ0)
  have hU_le := (vertexC1_sub_vertexP_bounds_UV s h hrm_lt.le).1
  have hP2_abs :
      |vertexP aL α r s ⟨1, one_lt_of_isOneDirectionExpanding h⟩| =
        (2 * α / (α - 1)) * (r * (n - 1 : ℝ)) := by
    rw [vertexP_abs_coord s hα hr0.le (by simp), boundM_def, Nat.choose_one_right,
      nat_sub_one_cast hn, pow_one]
    ring
  have hstep1 :
      |vertexP aL α r s ⟨1, one_lt_of_isOneDirectionExpanding h⟩| /
          (vertexC1 aL aR α - firstCoord (vertexP aL α r s)) ≤
        (2 * α / ((α - 1) * U)) * (r * (n - 1 : ℝ)) := by
    calc
      |vertexP aL α r s ⟨1, one_lt_of_isOneDirectionExpanding h⟩| /
          (vertexC1 aL aR α - firstCoord (vertexP aL α r s))
        ≤ |vertexP aL α r s ⟨1, one_lt_of_isOneDirectionExpanding h⟩| / U :=
          div_le_div_of_nonneg_left (abs_nonneg _) hU_pos hU_le
      _ = (2 * α / ((α - 1) * U)) * (r * (n - 1 : ℝ)) := by
          rw [hP2_abs]
          have hα1ne : α - 1 ≠ 0 := hα1.ne'
          have hUne : U ≠ 0 := hU_pos.ne'
          field_simp
  have hlin : (1 / 10 : ℝ) * α < (α - 1) * β * U / 6 := by
    have hU_mul : (α - 1) * β * U = 5 * α / 7 + 43 * β / 81 - 3 / 10 := by
      simp only [U]
      have hne : (α - 1) * β ≠ 0 := (mul_pos hα1 hβ0).ne'
      field_simp
    rw [hU_mul]
    linarith
  have hr_lt :
      r * (n - 1 : ℝ) < ((α - 1) * β * (1 / α + 1 / β - 1) * U) / (6 * α) := by
    have h1 : (1 / 10 : ℝ) < ((α - 1) * β * U) / (6 * α) := by
      rw [lt_div_iff₀ (by positivity : 0 < 6 * α)]
      linarith
    calc
      r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1) := hrC
      _ < (((α - 1) * β * U) / (6 * α)) * (1 / α + 1 / β - 1) :=
          mul_lt_mul_of_pos_right h1 hφ_pos
      _ = ((α - 1) * β * (1 / α + 1 / β - 1) * U) / (6 * α) := by ring
  have hstep2 :
      (2 * α / ((α - 1) * U)) * (r * (n - 1 : ℝ)) < (β * (1 / α + 1 / β - 1)) / 3 := by
    calc
      (2 * α / ((α - 1) * U)) * (r * (n - 1 : ℝ))
        < (2 * α / ((α - 1) * U)) * (((α - 1) * β * (1 / α + 1 / β - 1) * U) / (6 * α)) :=
          mul_lt_mul_of_pos_left hr_lt (by positivity)
      _ = (β * (1 / α + 1 / β - 1)) / 3 := by
          have hαne : α ≠ 0 := hα0.ne'
          have hα1ne : α - 1 ≠ 0 := hα1.ne'
          have hUne : U ≠ 0 := hU_pos.ne'
          field_simp
          ring
  exact lt_of_le_of_lt hstep1 hstep2

/-- Uniform positive lower bound on the ratio `(C_1 - P^{(s)}_1) / (C_1 - P^{(t)}_1)`
(`\label{le:QsPart3}`, `\label{eq:Qspart3}`). -/
lemma vertexC1_sub_vertexP_ratio_gt {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ} (s t : Fin n → Bool)
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrm : r * (n - 1 : ℝ) ≤ 1 / 10) :
    3 / (20 * β) <
      (vertexC1 aL aR α - firstCoord (vertexP aL α r s)) /
        (vertexC1 aL aR α - firstCoord (vertexP aL α r t)) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨_, hα, hβ, _, _, _, _⟩
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ0 : 0 < β := by linarith
  set U : ℝ := (5 * α / 7 + 43 * β / 81 - 3 / 10) / ((α - 1) * β)
  set V : ℝ := (9 * α / 7 + 119 * β / 81 + 3 / 10) / ((α - 1) * β)
  have hU_pos : 0 < U := div_pos (by linarith) (mul_pos hα1 hβ0)
  have hV_pos : 0 < V := div_pos (by linarith) (mul_pos hα1 hβ0)
  have hU_le := (vertexC1_sub_vertexP_bounds_UV s h hrm).1
  have ht_bounds := vertexC1_sub_vertexP_bounds_UV t h hrm
  have hden_pos : 0 < vertexC1 aL aR α - firstCoord (vertexP aL α r t) :=
    lt_of_lt_of_le hU_pos ht_bounds.1
  have hratio_ge :
      U / V ≤
        (vertexC1 aL aR α - firstCoord (vertexP aL α r s)) /
          (vertexC1 aL aR α - firstCoord (vertexP aL α r t)) :=
    (div_le_div_of_nonneg_left hU_pos.le hden_pos ht_bounds.2).trans
      (div_le_div_of_nonneg_right hU_le hden_pos.le)
  have hUV : 3 / (20 * β) < U / V := by
    rw [div_lt_div_iff₀ (by positivity) hV_pos]
    have hV_eq : 3 * V = (3 * (9 * α / 7 + 119 * β / 81 + 3 / 10)) / ((α - 1) * β) := by
      simp only [V]; ring
    have hU_eq :
        U * (20 * β) = (20 * β * (5 * α / 7 + 43 * β / 81 - 3 / 10)) / ((α - 1) * β) := by
      simp only [U]; ring
    rw [hV_eq, hU_eq]
    exact div_lt_div_of_pos_right (by nlinarith) (mul_pos hα1 hβ0)
  exact lt_of_lt_of_le hUV hratio_ge

/-- Lower bound `C_1 - f(Q^{(s)})_1 > β φ C_1 / 3` (`\label{eq:gQsinOmegaProof2}`). -/
lemma vertexC1_sub_firstCoord_bcnfMap_intersectionQ_gt {n : ℕ} {aL aR : Fin n → ℝ}
    {α β r : ℝ} {lamL lamR : Fin (n - 1) → ℂ} (s : Fin n → Bool)
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    (β * (1 / α + 1 / β - 1) * vertexC1 aL aR α) / 3 <
      vertexC1 aL aR α - firstCoord (bcnfMap aL aR (intersectionQ aL aR α r s)) := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, hβ, hr0, _, _, _⟩
  have hn0 : 0 < n := by omega
  have hn1 : 1 < n := one_lt_of_isOneDirectionExpanding h
  have hrm := (r_mul_pred_lt_one_tenth_of_rC hn hα hβ hr0 hrC).1.le
  have hC1_pos := vertexC1_pos h hrm
  have hP1_neg := (firstCoord_vertexP_bounds s h hrm).2
  have hden_pos : 0 < vertexC1 aL aR α - firstCoord (vertexP aL α r s) := by linarith
  have hfact :
      vertexC1 aL aR α - firstCoord (bcnfMap aL aR (intersectionQ aL aR α r s)) =
        vertexC1 aL aR α *
          (1 - 1 / vertexC1 aL aR α -
            vertexP aL α r s ⟨1, hn1⟩ /
              (vertexC1 aL aR α - firstCoord (vertexP aL α r s))) := by
    rw [firstCoord_eq_apply _ hn0, bcnfMap_intersectionQ_apply aL aR α r s hn0 ⟨0, hn0⟩]
    simp only [Nat.zero_add, hn1, ↓reduceDIte, ↓reduceIte]
    have hC1ne : vertexC1 aL aR α ≠ 0 := hC1_pos.ne'
    have hdenne : vertexC1 aL aR α - firstCoord (vertexP aL α r s) ≠ 0 := hden_pos.ne'
    field_simp
    ring
  have hpart1 := one_sub_inv_vertexC1_gt h hrC
  have hpart2 :
      vertexP aL α r s ⟨1, hn1⟩ / (vertexC1 aL aR α - firstCoord (vertexP aL α r s)) <
        (β * (1 / α + 1 / β - 1)) / 3 :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (le_abs_self _) hden_pos.le)
      (abs_vertexP_second_div_lt s h hrC)
  rw [hfact]
  calc
    (β * (1 / α + 1 / β - 1) * vertexC1 aL aR α) / 3
      = vertexC1 aL aR α * ((β * (1 / α + 1 / β - 1)) / 3) := by ring
    _ < vertexC1 aL aR α *
          (1 - 1 / vertexC1 aL aR α -
            vertexP aL α r s ⟨1, hn1⟩ /
              (vertexC1 aL aR α - firstCoord (vertexP aL α r s))) :=
        mul_lt_mul_of_pos_left (by linarith) hC1_pos

/-- Each image `f(Q^{(s)})` lies strictly to the left of the apex `C` (`f(Q^{(s)})_1 < C_1`)
(`\label{eq:gQsinOmegaProof2}`). -/
lemma firstCoord_bcnfMap_intersectionQ_lt_vertexC1 {n : ℕ} {aL aR : Fin n → ℝ}
    {α β r : ℝ} {lamL lamR : Fin (n - 1) → ℂ} (s : Fin n → Bool)
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1)) :
    firstCoord (bcnfMap aL aR (intersectionQ aL aR α r s)) < vertexC1 aL aR α := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, hβ, hr0, _, _, _⟩
  rcases r_mul_pred_lt_one_tenth_of_rC hn hα hβ hr0 hrC with ⟨hrm_lt, _, _, hφ_pos⟩
  have hC1_pos := vertexC1_pos h hrm_lt.le
  have hgt := vertexC1_sub_firstCoord_bcnfMap_intersectionQ_gt s h hrC
  have hβ0 : 0 < β := by linarith
  have : 0 < (β * (1 / α + 1 / β - 1) * vertexC1 aL aR α) / 3 := by positivity
  linarith

/-- Strict cross-section coordinate inequality `|f(Q^{(s)})_i| < |W^{(s,t)}_i|` for all
`i ≥ 2` and all sign patterns `s, t` (`\label{eq:gQsinOmegaProof20}`). -/
lemma bcnfMap_intersectionQ_coord_lt_W {n : ℕ} {aL aR : Fin n → ℝ} {α β r : ℝ}
    {lamL lamR : Fin (n - 1) → ℂ} (s t : Fin n → Bool)
    (h : IsOneDirectionExpanding aL aR α β r lamL lamR)
    (hrC : r * (n - 1 : ℝ) < (1 / 10) * (1 / α + 1 / β - 1))
    {i : Fin n} (hi : 1 ≤ i.val) :
    |bcnfMap aL aR (intersectionQ aL aR α r s) i| <
      ((vertexC1 aL aR α - firstCoord (bcnfMap aL aR (intersectionQ aL aR α r s))) /
        (vertexC1 aL aR α - firstCoord (vertexP aL α r t))) *
        |vertexP aL α r t i| := by
  rcases (isOneDirectionExpanding_def ..).mp h with ⟨hn, hα, hβ, hr0, _, _, _⟩
  have hn0 : 0 < n := by omega
  have hi0 : i.val ≠ 0 := by omega
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hβ0 : 0 < β := by linarith
  rcases r_mul_pred_lt_one_tenth_of_rC hn hα hβ hr0 hrC with ⟨hrm_lt, _, _, hφ_pos⟩
  have hrm : r * (n - 1 : ℝ) ≤ 1 / 10 := hrm_lt.le
  have hC1_pos := vertexC1_pos h hrm
  have hPs_neg := (firstCoord_vertexP_bounds s h hrm).2
  have hPt_neg := (firstCoord_vertexP_bounds t h hrm).2
  have hdens_pos : 0 < vertexC1 aL aR α - firstCoord (vertexP aL α r s) := by linarith
  have hdent_pos : 0 < vertexC1 aL aR α - firstCoord (vertexP aL α r t) := by linarith
  have hPt_abs : |vertexP aL α r t i| = boundM n α i.val * r ^ i.val :=
    vertexP_abs_coord t hα hr0.le hi
  have hPt_pos : 0 < |vertexP aL α r t i| := by
    rw [hPt_abs, boundM_def]
    have hch := choose_pos_of_fin i
    positivity
  rw [bcnfMap_intersectionQ_apply aL aR α r s hn0 i]
  simp only [hi0, ↓reduceIte, add_zero]
  by_cases hnext : i.val + 1 < n
  · simp only [hnext, ↓reduceDIte]
    have hnext_lt :
        |vertexP aL α r s ⟨i.val + 1, hnext⟩| <
          |vertexP aL α r t i| * ((r * (n - 1 : ℝ)) / 2) := by
      rw [vertexP_abs_coord s hα hr0.le (by simp), hPt_abs, boundM_def, boundM_def,
        choose_succ_div i, pow_succ]
      have hbase_pos : 0 < (2 * α / (α - 1)) * ((n - 1).choose i.val : ℝ) * r ^ i.val := by
        have hch := choose_pos_of_fin i
        positivity
      have hfac_lt :
          (((n - 1 - i.val : ℕ) : ℝ) / ((i.val + 1 : ℕ) : ℝ)) * r <
            (r * (n - 1 : ℝ)) / 2 := by
        calc
          (((n - 1 - i.val : ℕ) : ℝ) / ((i.val + 1 : ℕ) : ℝ)) * r
            < ((n - 1 : ℝ) / 2) * r := mul_lt_mul_of_pos_right (nat_sub_div_succ_lt hn hi) hr0
          _ = (r * (n - 1 : ℝ)) / 2 := by ring
      have heq :
          (2 * α / (α - 1)) *
              (((n - 1).choose i.val : ℝ) * ((n - 1 - i.val : ℕ) : ℝ) /
                ((i.val + 1 : ℕ) : ℝ)) * (r ^ i.val * r) =
            ((2 * α / (α - 1)) * ((n - 1).choose i.val : ℝ) * r ^ i.val) *
              ((((n - 1 - i.val : ℕ) : ℝ) / ((i.val + 1 : ℕ) : ℝ)) * r) := by ring
      rw [heq]
      exact mul_lt_mul_of_pos_left hfac_lt hbase_pos
    have hfrac_pos : 0 < vertexC1 aL aR α / (vertexC1 aL aR α - firstCoord (vertexP aL α r s)) :=
      div_pos hC1_pos hdens_pos
    have hcoeff_lt :
        (vertexC1 aL aR α / (vertexC1 aL aR α - firstCoord (vertexP aL α r s))) *
            ((r * (n - 1 : ℝ)) / 2) <
          (vertexC1 aL aR α - firstCoord (bcnfMap aL aR (intersectionQ aL aR α r s))) /
            (vertexC1 aL aR α - firstCoord (vertexP aL α r t)) := by
      have hprod_gt := mul_lt_mul'' (vertexC1_sub_vertexP_ratio_gt s t h hrm)
        (vertexC1_sub_firstCoord_bcnfMap_intersectionQ_gt s h hrC)
        (by positivity) (by positivity)
      have hprod_div :
          ((1 / 10) * (1 / α + 1 / β - 1) * vertexC1 aL aR α) /
              (2 * (vertexC1 aL aR α - firstCoord (vertexP aL α r s))) <
            (vertexC1 aL aR α - firstCoord (bcnfMap aL aR (intersectionQ aL aR α r s))) /
              (vertexC1 aL aR α - firstCoord (vertexP aL α r t)) := by
        have hdiv := div_lt_div_of_pos_right hprod_gt hdens_pos
        have hβne : β ≠ 0 := hβ0.ne'
        have hdensne : vertexC1 aL aR α - firstCoord (vertexP aL α r s) ≠ 0 := hdens_pos.ne'
        have hdentne : vertexC1 aL aR α - firstCoord (vertexP aL α r t) ≠ 0 := hdent_pos.ne'
        have hlhs :
            (3 / (20 * β)) * ((β * (1 / α + 1 / β - 1) * vertexC1 aL aR α) / 3) /
                (vertexC1 aL aR α - firstCoord (vertexP aL α r s)) =
              ((1 / 10) * (1 / α + 1 / β - 1) * vertexC1 aL aR α) /
                (2 * (vertexC1 aL aR α - firstCoord (vertexP aL α r s))) := by
          field_simp
          ring
        have hrhs :
            ((vertexC1 aL aR α - firstCoord (vertexP aL α r s)) /
              (vertexC1 aL aR α - firstCoord (vertexP aL α r t))) *
              (vertexC1 aL aR α - firstCoord (bcnfMap aL aR (intersectionQ aL aR α r s))) /
                (vertexC1 aL aR α - firstCoord (vertexP aL α r s)) =
              (vertexC1 aL aR α - firstCoord (bcnfMap aL aR (intersectionQ aL aR α r s))) /
                (vertexC1 aL aR α - firstCoord (vertexP aL α r t)) := by
          field_simp
        rwa [hlhs, hrhs] at hdiv
      have hstep :
          (vertexC1 aL aR α / (vertexC1 aL aR α - firstCoord (vertexP aL α r s))) *
              ((r * (n - 1 : ℝ)) / 2) <
            ((1 / 10) * (1 / α + 1 / β - 1) * vertexC1 aL aR α) /
              (2 * (vertexC1 aL aR α - firstCoord (vertexP aL α r s))) := by
        have hrew :
            ((1 / 10) * (1 / α + 1 / β - 1) * vertexC1 aL aR α) /
                (2 * (vertexC1 aL aR α - firstCoord (vertexP aL α r s))) =
              (vertexC1 aL aR α / (vertexC1 aL aR α - firstCoord (vertexP aL α r s))) *
                (((1 / 10) * (1 / α + 1 / β - 1)) / 2) := by
          have hdensne : vertexC1 aL aR α - firstCoord (vertexP aL α r s) ≠ 0 := hdens_pos.ne'
          field_simp
        rw [hrew]
        exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hrC (by norm_num)) hfrac_pos
      exact hstep.trans hprod_div
    calc
      |(vertexC1 aL aR α / (vertexC1 aL aR α - firstCoord (vertexP aL α r s))) *
          vertexP aL α r s ⟨i.val + 1, hnext⟩|
        = (vertexC1 aL aR α / (vertexC1 aL aR α - firstCoord (vertexP aL α r s))) *
            |vertexP aL α r s ⟨i.val + 1, hnext⟩| := by
          rw [abs_mul, abs_of_pos hfrac_pos]
      _ < (vertexC1 aL aR α / (vertexC1 aL aR α - firstCoord (vertexP aL α r s))) *
            (|vertexP aL α r t i| * ((r * (n - 1 : ℝ)) / 2)) :=
          mul_lt_mul_of_pos_left hnext_lt hfrac_pos
      _ = ((vertexC1 aL aR α / (vertexC1 aL aR α - firstCoord (vertexP aL α r s))) *
            ((r * (n - 1 : ℝ)) / 2)) * |vertexP aL α r t i| := by ring
      _ < ((vertexC1 aL aR α - firstCoord (bcnfMap aL aR (intersectionQ aL aR α r s))) /
            (vertexC1 aL aR α - firstCoord (vertexP aL α r t))) *
            |vertexP aL α r t i| :=
          mul_lt_mul_of_pos_right hcoeff_lt hPt_pos
  · simp only [hnext, ↓reduceDIte, abs_zero]
    have hnum_pos :
        0 < vertexC1 aL aR α - firstCoord (bcnfMap aL aR (intersectionQ aL aR α r s)) :=
      sub_pos.mpr (firstCoord_bcnfMap_intersectionQ_lt_vertexC1 s h hrC)
    exact mul_pos (div_pos hnum_pos hdent_pos) hPt_pos

end Papers.arxiv_2410_22563
