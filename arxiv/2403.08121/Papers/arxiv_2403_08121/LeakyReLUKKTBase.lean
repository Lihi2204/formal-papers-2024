module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Early
   Directional Convergence in Deep Homogeneous Neural Networks for Small Initializations",
   arXiv:2403.08121 (v1), https://arxiv.org/abs/2403.08121. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08121.FeedForwardBackprop
public import Papers.arxiv_2403_08121.FeedForwardBalance
public import Papers.arxiv_2403_08121.PolyLeakyReLURankOne

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Piecewise-Linear Calculus and Perturbation Helpers for Leaky ReLU KKT (Theorem 3)

Auxiliary piecewise-linear iteration identities, off-hyperplane directional linearization of
`reducedNCF`, smooth neighborhood perturbations of rank-one Leaky ReLU networks, and Bouligand
backpropagation convergence for Akshay Kumar and Jarvis Haupt, *"Early Directional Convergence in
Deep Homogeneous Neural Networks for Small Initializations"*, `arXiv:2403.08121v1` (2025),
verified under standard Lean axioms.

## Main declarations

- `exists_off_hyperplane_vec`, `exists_reg_grad_eq_of_differentiableAt`,
  `clarkeGradSubdiff_reducedNCF_smul_pos`, `euler_homogeneous_of_mem_clarkeGradSubdiff`
- `perturbed_rankOne_hasGradientAt`, `two_layer_row_mem_clarkeGradSubdiff`,
  `off_hyperplane_row_mem_clarkeGradSubdiff`

## Source correspondence

- Supporting variational and piecewise-linear lemmas for Theorem 3 (`\label{L_layer_relu_ncf}`,
  `main.tex`, lines 285–301 and 1251–1513).

## Formalization Notes

None for the auxiliary results in this module.
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace Matrix

namespace Papers.arxiv_2403_08121

private abbrev ES (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Piecewise-Linear Iteration Calculus for Leaky ReLU -/

private lemma leakyReLU_of_nonneg (α : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    leakyReLU α x = max 1 α * x := by
  rw [leakyReLU_apply, mul_comm]; simpa [mul_comm] using (mul_max_of_nonneg (1 : ℝ) α hx).symm

private lemma leakyReLU_of_nonpos (α : ℝ) {x : ℝ} (hx : x ≤ 0) :
    leakyReLU α x = min 1 α * x := by
  rw [leakyReLU_apply,
    show max x (α * x) = -min (-x * 1) (-x * α) by simp [min_neg_neg, mul_comm],
    ← mul_min_of_nonneg (1 : ℝ) α (neg_nonneg.mpr hx)]; ring

private lemma leakyReLU_smul_nonneg (α : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    leakyReLU α (c * x) = c * leakyReLU α x := by
  rw [leakyReLU_apply, leakyReLU_apply, show α * (c * x) = c * (α * x) by ring,
    ← mul_max_of_nonneg x (α * x) hc]

private lemma iterate_leakyReLU_smul_nonneg (α : ℝ) (q : ℕ) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    (leakyReLU α)^[q] (c * x) = c * (leakyReLU α)^[q] x := by
  induction q with
  | zero => simp
  | succ q ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      leakyReLU_smul_nonneg α hc]

private lemma iterate_leakyReLU_zero (α : ℝ) (q : ℕ) : (leakyReLU α)^[q] 0 = 0 := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Function.iterate_succ_apply', ih, leakyReLU_zero_right]

private noncomputable def posSlope (α : ℝ) (q : ℕ) : ℝ := (max 1 α) ^ q

private noncomputable def negSlope (α : ℝ) (q : ℕ) : ℝ :=
  if q = 0 then 1 else if α = 0 then 0 else if 0 < α then (min 1 α) ^ q
  else α * (max 1 α) ^ (q - 1)

private lemma posSlope_pos (α : ℝ) (q : ℕ) : 0 < posSlope α q :=
  pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 α)) q

private lemma posSlope_succ (α : ℝ) (q : ℕ) : posSlope α (q + 1) = max 1 α * posSlope α q := by
  simp [posSlope, pow_succ']

private lemma iterate_leakyReLU_of_nonneg (α : ℝ) (q : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (leakyReLU α)^[q] x = posSlope α q * x := by
  induction q with
  | zero => simp [posSlope]
  | succ q ih =>
      rw [Function.iterate_succ_apply', ih,
        leakyReLU_of_nonneg α (mul_nonneg (posSlope_pos α q).le hx), posSlope_succ]; ring

private lemma iterate_leakyReLU_of_nonpos (α : ℝ) (q : ℕ) {x : ℝ} (hx : x ≤ 0) :
    (leakyReLU α)^[q] x = negSlope α q * x := by
  cases q with
  | zero => simp [negSlope]
  | succ q =>
      rw [Function.iterate_succ_apply, leakyReLU_of_nonpos α hx]
      rcases lt_trichotomy α 0 with hα | rfl | hα
      · have hmin : min 1 α = α := min_eq_right (by linarith)
        rw [hmin, iterate_leakyReLU_of_nonneg α q (mul_nonneg_of_nonpos_of_nonpos hα.le hx)]
        simp [negSlope, posSlope, hα.ne, not_lt.2 hα.le]; ring
      · simp [negSlope, iterate_leakyReLU_zero]
      · have hmin_pos : 0 < min 1 α := lt_min zero_lt_one hα
        have hstep : ∀ k : ℕ, (leakyReLU α)^[k] (min 1 α * x) = (min 1 α) ^ (k + 1) * x := by
          intro k; induction k with
          | zero => simp
          | succ k ihk =>
              rw [Function.iterate_succ_apply', ihk,
                leakyReLU_of_nonpos α (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hmin_pos.le _)
                  hx), pow_succ']; ring
        rw [hstep q]; simp [negSlope, hα.ne', hα]

private lemma hasDerivAt_iterate_leakyReLU_pos (α : ℝ) (q : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt ((leakyReLU α)^[q]) (posSlope α q) x := by
  refine (((hasDerivAt_id x).const_mul (posSlope α q)).congr_deriv
    (mul_one _)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact iterate_leakyReLU_of_nonneg α q hy.le

private lemma hasDerivAt_iterate_leakyReLU_neg (α : ℝ) (q : ℕ) {x : ℝ} (hx : x < 0) :
    HasDerivAt ((leakyReLU α)^[q]) (negSlope α q) x := by
  refine (((hasDerivAt_id x).const_mul (negSlope α q)).congr_deriv
    (mul_one _)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y hy
  exact iterate_leakyReLU_of_nonpos α q hy.le

private lemma hasDerivAt_iterate_leakyReLU_ne_zero (α : ℝ) (q : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt ((leakyReLU α)^[q]) (if 0 < x then posSlope α q else negSlope α q) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · simpa [not_lt.2 hlt.le] using hasDerivAt_iterate_leakyReLU_neg α q hlt
  · simpa [hgt] using hasDerivAt_iterate_leakyReLU_pos α q hgt

private lemma deriv_iterate_leakyReLU_mul_self (α : ℝ) (q : ℕ) {x : ℝ} (hx : x ≠ 0) :
    deriv ((leakyReLU α)^[q]) x * x = (leakyReLU α)^[q] x := by
  rw [(hasDerivAt_iterate_leakyReLU_ne_zero α q hx).deriv]
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · simp [not_lt.2 hlt.le, iterate_leakyReLU_of_nonpos α q hlt.le]
  · simp [hgt, iterate_leakyReLU_of_nonneg α q hgt.le]

/-! ### 2. Off-Hyperplane Regularity and Positive Homogeneity of `reducedNCF` -/

/-- Existence of a direction `h₀` not orthogonal to any nonzero sample `X i`. -/
theorem exists_off_hyperplane_vec {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ h₀ : EuclideanSpace ℝ (Fin d), ∀ i : Fin n, X i ≠ 0 → ⟪X i, h₀⟫_ℝ ≠ 0 := by
  classical
  suffices hfin : ∀ S : Finset (Fin n),
      ∃ h₀ : ES d, ∀ i ∈ S, X i ≠ 0 → ⟪X i, h₀⟫_ℝ ≠ 0 by
    obtain ⟨h₀, hh₀⟩ := hfin Finset.univ
    exact ⟨h₀, fun i hi ↦ hh₀ i (Finset.mem_univ i) hi⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
      obtain ⟨h, hh⟩ := ih
      by_cases hXa : X a = 0 ∨ ⟪X a, h⟫_ℝ ≠ 0
      · refine ⟨h, fun i hi hXi ↦ ?_⟩
        rcases Finset.mem_insert.1 hi with rfl | hiS
        · exact hXa.resolve_left hXi
        · exact hh i hiS hXi
      · push Not at hXa
        let f : Fin n → ℝ := fun j ↦
          |⟪X j, h⟫_ℝ| / (if ⟪X j, X a⟫_ℝ = 0 then 1 else |⟪X j, X a⟫_ℝ|)
        have hf_nn : ∀ j : Fin n, 0 ≤ f j := fun j ↦
          div_nonneg (abs_nonneg _) (by split_ifs <;> positivity)
        let B : ℝ := ∑ j ∈ S, f j
        have hB : 0 ≤ B := Finset.sum_nonneg fun j _ ↦ hf_nn j
        let t : ℝ := B + 1
        have ht : 0 < t := by linarith
        refine ⟨h + t • X a, fun i hi hXi ↦ ?_⟩
        rw [inner_add_right, real_inner_smul_right]
        rcases Finset.mem_insert.1 hi with rfl | hiS
        · rw [hXa.2, zero_add, real_inner_self_eq_norm_sq]
          exact mul_ne_zero ht.ne' (pow_ne_zero 2 (norm_ne_zero_iff.2 hXi))
        · have hih := hh i hiS hXi
          by_cases hc : ⟪X i, X a⟫_ℝ = 0
          · simp [hc, hih]
          · have hle : |⟪X i, h⟫_ℝ| / |⟪X i, X a⟫_ℝ| ≤ B := by
              have hterm : f i ≤ B := Finset.single_le_sum (fun j _ ↦ hf_nn j) hiS
              simpa [f, hc] using hterm
            have hlt : |⟪X i, h⟫_ℝ| < t * |⟪X i, X a⟫_ℝ| :=
              (div_lt_iff₀ (abs_pos.2 hc)).1 (by linarith)
            intro heq
            have habs : |⟪X i, h⟫_ℝ| = t * |⟪X i, X a⟫_ℝ| := by
              have : ⟪X i, h⟫_ℝ = -(t * ⟪X i, X a⟫_ℝ) := eq_neg_of_add_eq_zero_left heq
              rw [this, abs_neg, abs_mul, abs_of_pos ht]
            linarith

private lemma inner_same_sign_of_small {d n : ℕ} (X : Fin n → ES d) (u : ES d)
    (h : ES d) (hbd : ∀ i : Fin n, ⟪X i, u⟫_ℝ ≠ 0 → ‖X i‖ * ‖h‖ < |⟪X i, u⟫_ℝ|) (i : Fin n) :
    (0 < ⟪X i, u⟫_ℝ → 0 < ⟪X i, u + h⟫_ℝ) ∧
      (⟪X i, u⟫_ℝ < 0 → ⟪X i, u + h⟫_ℝ < 0) := by
  have hstep (hne : ⟪X i, u⟫_ℝ ≠ 0) : |⟪X i, h⟫_ℝ| < |⟪X i, u⟫_ℝ| :=
    lt_of_le_of_lt (abs_real_inner_le_norm _ _) (hbd i hne)
  refine ⟨fun hgt ↦ ?_, fun hlt ↦ ?_⟩
  · have h1 := hstep (ne_of_gt hgt)
    rw [abs_of_pos hgt, abs_lt] at h1
    rw [inner_add_right]; linarith
  · have h1 := hstep (ne_of_lt hlt)
    rw [abs_of_neg hlt, abs_lt] at h1
    rw [inner_add_right]; linarith

/-- At any differentiability point `u` of `reducedNCF (leakyReLU α) numIter X y`, there exist
arbitrarily close off-hyperplane vectors `v` with the exact same gradient. -/
theorem exists_reg_grad_eq_of_differentiableAt {d n : ℕ} (α : ℝ) (numIter : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    {u : EuclideanSpace ℝ (Fin d)}
    (hu : DifferentiableAt ℝ (reducedNCF (leakyReLU α) numIter X y) u)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : EuclideanSpace ℝ (Fin d),
      ‖v - u‖ < ε ∧ (∀ i : Fin n, X i ≠ 0 → ⟪X i, v⟫_ℝ ≠ 0) ∧
        gradient (reducedNCF (leakyReLU α) numIter X y) v =
          gradient (reducedNCF (leakyReLU α) numIter X y) u := by
  let g := reducedNCF (leakyReLU α) numIter X y
  obtain ⟨h₀, hh₀⟩ := exists_off_hyperplane_vec X
  let φ : ES d → ℝ := fun h ↦ ∑ i : Fin n, y.ofLp i *
    (if 0 < ⟪X i, u⟫_ℝ then posSlope α numIter * ⟪X i, h⟫_ℝ
      else if ⟪X i, u⟫_ℝ < 0 then negSlope α numIter * ⟪X i, h⟫_ℝ
      else (leakyReLU α)^[numIter] ⟪X i, h⟫_ℝ)
  have hlin_of_bd {h : ES d} {t : ℝ} (ht : 0 < t)
      (hbd : ∀ i : Fin n, ⟪X i, u⟫_ℝ ≠ 0 → ‖X i‖ * (t * ‖h‖) < |⟪X i, u⟫_ℝ|) :
      g (u + t • h) = g u + t * φ h := by
    have hbd' : ∀ i : Fin n, ⟪X i, u⟫_ℝ ≠ 0 → ‖X i‖ * ‖t • h‖ < |⟪X i, u⟫_ℝ| := by
      intro i hi0; rw [norm_smul, Real.norm_of_nonneg ht.le]; exact hbd i hi0
    simp only [g, φ, reducedNCF_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hs := inner_same_sign_of_small X u (t • h) hbd' i
    rcases lt_trichotomy ⟪X i, u⟫_ℝ 0 with hlt | heq | hgt
    · have hneg := hs.2 hlt
      simp only [not_lt.2 hlt.le, ↓reduceIte, hlt]
      rw [iterate_leakyReLU_of_nonpos α numIter hneg.le,
        iterate_leakyReLU_of_nonpos α numIter hlt.le, inner_add_right, real_inner_smul_right]
      ring
    · simp only [heq, lt_irrefl, ↓reduceIte, inner_add_right, zero_add, real_inner_smul_right,
        iterate_leakyReLU_zero, mul_zero]
      rw [iterate_leakyReLU_smul_nonneg α numIter ht.le]; ring
    · have hpos := hs.1 hgt
      simp only [hgt, ↓reduceIte]
      rw [iterate_leakyReLU_of_nonneg α numIter hpos.le,
        iterate_leakyReLU_of_nonneg α numIter hgt.le, inner_add_right, real_inner_smul_right]
      ring
  let term : Fin n → ℝ := fun j ↦ ‖X j‖ / |⟪X j, u⟫_ℝ|
  have hterm_nn : ∀ j : Fin n, 0 ≤ term j := fun j ↦ div_nonneg (norm_nonneg _) (abs_nonneg _)
  let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ ⟪X j, u⟫_ℝ ≠ 0)
  let sumS : ℝ := ∑ j ∈ S, term j
  have hsumS : 0 ≤ sumS := Finset.sum_nonneg fun j _ ↦ hterm_nn j
  have hφ_eq (h : ES d) : φ h = ⟪gradient g u, h⟫_ℝ := by
    let M : ℝ := 1 + sumS * ‖h‖
    have hM : 0 < M := by linarith [mul_nonneg hsumS (norm_nonneg h)]
    have hd0 : HasDerivAt (fun t : ℝ ↦ g (u + t • h)) ⟪gradient g u, h⟫_ℝ 0 := by
      have hfd : HasFDerivAt g (innerSL ℝ (gradient g u)) (u + (0 : ℝ) • h) := by
        rw [zero_smul, add_zero]; exact hasGradientAt_iff_hasFDerivAt.1 hu.hasGradientAt
      have hline : HasDerivAt (fun t : ℝ ↦ u + t • h) h 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add u
      simpa only [Function.comp_def, innerSL_apply_apply] using hfd.comp_hasDerivAt 0 hline
    have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (u + t • h) - g u)) (𝓝[>] 0)
        (𝓝 ⟪gradient g u, h⟫_ℝ) := by
      have h1 := hasDerivAt_iff_tendsto_slope_zero.1 hd0
      simpa using h1.mono_left
        (nhdsWithin_mono 0 (s := Ioi (0 : ℝ)) fun x hx ↦ Set.mem_compl_singleton_iff.2 hx.ne')
    have hconst : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (u + t • h) - g u)) (𝓝[>] 0) (𝓝 (φ h)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (inv_pos.2 hM)] with t ht
      have hlin := hlin_of_bd (h := h) ht.1 fun i hi0 ↦ ?_
      · rw [hlin, add_sub_cancel_left, smul_eq_mul, inv_mul_cancel_left₀ ht.1.ne']
      · have hle : term i ≤ sumS :=
          Finset.single_le_sum (fun j _ ↦ hterm_nn j)
            (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi0⟩)
        have h1 : ‖X i‖ ≤ sumS * |⟪X i, u⟫_ℝ| := (div_le_iff₀ (abs_pos.2 hi0)).1 hle
        have h2 : t * (sumS * ‖h‖) < 1 := by
          by_cases hsh : sumS * ‖h‖ = 0
          · rw [hsh, mul_zero]; exact zero_lt_one
          · calc t * (sumS * ‖h‖) < M⁻¹ * (sumS * ‖h‖) :=
                  mul_lt_mul_of_pos_right ht.2 (lt_of_le_of_ne
                    (mul_nonneg hsumS (norm_nonneg h)) (Ne.symm hsh))
              _ < 1 := by rw [inv_mul_eq_div, div_lt_one hM]; linarith
        calc ‖X i‖ * (t * ‖h‖) ≤ (sumS * |⟪X i, u⟫_ℝ|) * (t * ‖h‖) :=
              mul_le_mul_of_nonneg_right h1 (mul_nonneg ht.1.le (norm_nonneg h))
          _ = (t * (sumS * ‖h‖)) * |⟪X i, u⟫_ℝ| := by ring
          _ < 1 * |⟪X i, u⟫_ℝ| := mul_lt_mul_of_pos_right h2 (abs_pos.2 hi0)
          _ = |⟪X i, u⟫_ℝ| := one_mul _
    exact tendsto_nhds_unique hconst hsl
  let B₀ : ℝ := 1 + (‖h₀‖ + 1) * sumS + (‖h₀‖ + 1) / ε
  have hB₀ : 0 < B₀ := by
    have : 0 ≤ (‖h₀‖ + 1) * sumS := mul_nonneg (by positivity) hsumS
    have : 0 < (‖h₀‖ + 1) / ε := div_pos (by positivity) hε
    linarith
  let t : ℝ := B₀⁻¹
  have ht : 0 < t := inv_pos.2 hB₀
  have hbd_gen {h : ES d} (hh : ‖h‖ ≤ ‖h₀‖ + 1) (i : Fin n) (hi0 : ⟪X i, u⟫_ℝ ≠ 0) :
      ‖X i‖ * (t * ‖h‖) < |⟪X i, u⟫_ℝ| := by
    have hle : term i ≤ sumS :=
      Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi0⟩)
    have h1 : ‖X i‖ ≤ sumS * |⟪X i, u⟫_ℝ| := (div_le_iff₀ (abs_pos.2 hi0)).1 hle
    have h2 : t * ((‖h₀‖ + 1) * sumS) < 1 := by
      calc t * ((‖h₀‖ + 1) * sumS) ≤ B₀⁻¹ * ((‖h₀‖ + 1) * sumS) := le_rfl
        _ < 1 := by
            rw [inv_mul_eq_div, div_lt_one hB₀]
            have : 0 < (‖h₀‖ + 1) / ε := div_pos (by positivity) hε
            linarith
    calc ‖X i‖ * (t * ‖h‖) ≤ ‖X i‖ * (t * (‖h₀‖ + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh ht.le) (norm_nonneg _)
      _ ≤ (sumS * |⟪X i, u⟫_ℝ|) * (t * (‖h₀‖ + 1)) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg ht.le (by positivity))
      _ = (t * ((‖h₀‖ + 1) * sumS)) * |⟪X i, u⟫_ℝ| := by ring
      _ < 1 * |⟪X i, u⟫_ℝ| := mul_lt_mul_of_pos_right h2 (abs_pos.2 hi0)
      _ = |⟪X i, u⟫_ℝ| := one_mul _
  refine ⟨u + t • h₀, ?_, ?_, ?_⟩
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    calc t * ‖h₀‖ < B₀⁻¹ * (‖h₀‖ + 1) := mul_lt_mul_of_pos_left (by linarith) ht
      _ ≤ ε := by
          rw [inv_mul_eq_div, div_le_iff₀ hB₀]
          have hdiv : (‖h₀‖ + 1) / ε * ε = ‖h₀‖ + 1 := div_mul_cancel₀ _ hε.ne'
          have hnn : 0 ≤ (‖h₀‖ + 1) * sumS * ε := by positivity
          nlinarith
  · intro i hXi
    by_cases hi0 : ⟪X i, u⟫_ℝ = 0
    · rw [inner_add_right, real_inner_smul_right, hi0, zero_add]
      exact mul_ne_zero ht.ne' (hh₀ i hXi)
    · have hs := inner_same_sign_of_small X u (t • h₀) (fun j hj0 ↦ by
        rw [norm_smul, Real.norm_of_nonneg ht.le]
        exact hbd_gen (by linarith : ‖h₀‖ ≤ ‖h₀‖ + 1) j hj0) i
      rcases lt_or_gt_of_ne hi0 with hlt | hgt
      · exact (hs.2 hlt).ne
      · exact (hs.1 hgt).ne'
  · have haff : g =ᶠ[𝓝 (u + t • h₀)] fun w ↦ g u + ⟪gradient g u, w - u⟫_ℝ := by
      filter_upwards [Metric.ball_mem_nhds (u + t • h₀) ht] with w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      let h : ES d := t⁻¹ • (w - u)
      have hh_norm : ‖h‖ ≤ ‖h₀‖ + 1 := by
        have hdiff : h - h₀ = t⁻¹ • (w - (u + t • h₀)) := by
          dsimp only [h]
          rw [sub_add_eq_sub_sub, smul_sub, smul_sub, smul_sub, inv_smul_smul₀ ht.ne']
        have h1 : ‖h - h₀‖ < 1 := by
          rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
          exact (inv_mul_lt_iff₀ ht).2 (by simpa using hw)
        linarith [norm_sub_norm_le h h₀]
      have hw_eq : w = u + t • h := by
        dsimp only [h]; rw [smul_inv_smul₀ ht.ne', add_sub_cancel]
      calc g w = g (u + t • h) := by rw [hw_eq]
        _ = g u + t * φ h := hlin_of_bd ht (fun j hj0 ↦ hbd_gen hh_norm j hj0)
        _ = g u + t * ⟪gradient g u, h⟫_ℝ := by rw [hφ_eq h]
        _ = g u + ⟪gradient g u, w - u⟫_ℝ := by
            dsimp only [h]; rw [real_inner_smul_right, mul_inv_cancel_left₀ ht.ne']
    have hgrad_aff : HasGradientAt (fun w : ES d ↦ g u + ⟪gradient g u, w - u⟫_ℝ)
        (gradient g u) (u + t • h₀) := by
      have h1 : HasFDerivAt (fun w : ES d ↦ g u + ⟪gradient g u, w - u⟫_ℝ)
          (innerSL ℝ (gradient g u)) (u + t • h₀) := by
        have hsub : HasFDerivAt (fun w : ES d ↦ w - u) (ContinuousLinearMap.id ℝ (ES d))
            (u + t • h₀) := (hasFDerivAt_id (u + t • h₀)).sub_const u
        simpa using ((innerSL ℝ (gradient g u)).hasFDerivAt.comp (u + t • h₀) hsub).const_add
          (g u)
      exact hasGradientAt_iff_hasFDerivAt.2 h1
    exact (hgrad_aff.congr_of_eventuallyEq haff).gradient

private lemma limsup_comp_le {α β : Type*} {l : Filter α} {l' : Filter β} {Φ : α → β}
    (hΦ : Tendsto Φ l l') (f : β → EReal) :
    Filter.limsup (fun x ↦ f (Φ x)) l ≤ Filter.limsup f l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]; exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

/-- Positive 1-homogeneity invariance of
`clarkeGradSubdiff (reducedNCF (leakyReLU α) numIter X y)`. -/
theorem clarkeGradSubdiff_reducedNCF_smul_pos {d n : ℕ} (α : ℝ) (numIter : ℕ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 < c) :
    VariationalAnalysis.clarkeGradSubdiff (reducedNCF (leakyReLU α) numIter X y) (c • u) =
      VariationalAnalysis.clarkeGradSubdiff (reducedNCF (leakyReLU α) numIter X y) u := by
  let g := reducedNCF (leakyReLU α) numIter X y
  have hhom (z : ES d) : g (c • z) = c * g z := by
    simp only [g, reducedNCF_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, iterate_leakyReLU_smul_nonneg α numIter hc.le]; ring
  have hle (w : ES d) {a : ℝ} (ha : 0 < a) (hha : ∀ z : ES d, g (a • z) = a * g z)
      (v : ES d) :
      VariationalAnalysis.clarkeDirDeriv g w v ≤
        VariationalAnalysis.clarkeDirDeriv g (a • w) v := by
    have hscale : Tendsto (fun p : ES d × ℝ ↦ (a • p.1, a * p.2))
        (𝓝 w ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (a • w) ×ˢ 𝓝[>] (0 : ℝ)) := by
      refine ((continuous_const_smul a).tendsto w |>.comp tendsto_fst).prodMk
        (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have hcont : Continuous (fun p : ES d × ℝ ↦ a * p.2) :=
          continuous_const.mul continuous_snd
        have hlim : Tendsto (fun p : ES d × ℝ ↦ a * p.2) (𝓝 (w, (0 : ℝ))) (𝓝 0) := by
          simpa using hcont.tendsto (w, (0 : ℝ))
        exact hlim.mono_left
          (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
      · filter_upwards [prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))]
          with p hp; exact mul_pos ha hp.2
    have hcomp := limsup_comp_le hscale
      (fun p : ES d × ℝ ↦ (((g (p.1 + p.2 • v) - g p.1) / p.2 : ℝ) : EReal))
    rw [VariationalAnalysis.clarkeDirDeriv_def, VariationalAnalysis.clarkeDirDeriv_def]
    refine le_of_eq_of_le (Filter.limsup_congr (.of_forall fun p ↦ ?_)) hcomp
    have heq : (g (p.1 + p.2 • v) - g p.1) / p.2 =
        (g (a • p.1 + (a * p.2) • v) - g (a • p.1)) / (a * p.2) := by
      rw [mul_smul, ← smul_add, hha, hha, ← mul_sub, mul_div_mul_left _ _ ha.ne']
    exact congrArg (fun r : ℝ ↦ (r : EReal)) heq
  have hhom_inv (z : ES d) : g (c⁻¹ • z) = c⁻¹ * g z := by
    have h1 := hhom (c⁻¹ • z); rw [smul_inv_smul₀ hc.ne'] at h1
    rw [h1, inv_mul_cancel_left₀ hc.ne']
  have hdir (v : ES d) : VariationalAnalysis.clarkeDirDeriv g (c • u) v =
      VariationalAnalysis.clarkeDirDeriv g u v := by
    refine le_antisymm ?_ (hle u hc hhom v)
    simpa [inv_smul_smul₀ hc.ne'] using hle (c • u) (inv_pos.2 hc) hhom_inv v
  ext ξ
  change (∀ v, (⟪ξ, v⟫_ℝ : EReal) ≤ VariationalAnalysis.clarkeDirDeriv g (c • u) v) ↔
    (∀ v, (⟪ξ, v⟫_ℝ : EReal) ≤ VariationalAnalysis.clarkeDirDeriv g u v)
  simp only [hdir]

/-! ### 3. Euler Homogeneity and Perturbed Rank-One Gradients -/

private noncomputable def dualSymm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] : (H →L[ℝ] ℝ) →ₗ[ℝ] H :=
  (InnerProductSpace.toDual ℝ H).symm.toLinearMap

@[simp]
private lemma innerSL_dualSymm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ξ : H →L[ℝ] ℝ) :
    innerSL ℝ (dualSymm ξ) = ξ := by
  ext w; exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H) (y := ξ) (x := w)

@[simp]
private lemma dualSymm_innerSL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (v : H) :
    dualSymm (innerSL ℝ v) = v := ext_inner_right ℝ fun w ↦ by
  change innerSL ℝ (dualSymm (innerSL ℝ v)) w = ⟪v, w⟫_ℝ; rw [innerSL_dualSymm]; rfl

/-- Euler's identity `⟪ξ, u⟫_ℝ = k * f u` for any Clarke subgradient `ξ ∈ clarkeGradSubdiff f u`
of a locally Lipschitz, positively `k`-homogeneous function `f`. -/
theorem euler_homogeneous_of_mem_clarkeGradSubdiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) {f : E → ℝ}
    (hf_lip : LocallyLipschitz f) (hhom : ∀ (c : ℝ) (z : E), 0 < c → f (c • z) = c ^ k * f z)
    (u ξ : E) (hξ : ξ ∈ VariationalAnalysis.clarkeGradSubdiff f u) :
    ⟪ξ, u⟫_ℝ = (k : ℝ) * f u := by
  have hdiff (z : E) (hz : DifferentiableAt ℝ f z) : fderiv ℝ f z z = (k : ℝ) * f z := by
    have hγ : HasDerivAt (fun t : ℝ ↦ (1 + t) • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).smul_const z
    have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ k * f z) ((k : ℝ) * f z) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).pow k).mul_const (f z)
    have hev : (fun t : ℝ ↦ f ((1 + t) • z)) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ (1 + t) ^ k * f z := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
      exact hhom (1 + t) z (by linarith [mem_Ioi.1 ht])
    exact (HasFDerivAt.comp_hasDerivAt 0 (by simpa using hz.hasFDerivAt) hγ).unique
      (hpow.congr_of_eventuallyEq hev)
  have hξ_cj : innerSL ℝ ξ ∈ VariationalAnalysis.clarkeJacobian f u := by
    rw [VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff
      (VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf_lip u)]
    exact hξ
  let L : (E →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun φ ↦ φ u, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hB : L '' VariationalAnalysis.bouligandJacobian f u ⊆ {(k : ℝ) * f u} := by
    rintro _ ⟨φ, ⟨z, hz_lim, hz_diff, hzf⟩, rfl⟩
    exact tendsto_nhds_unique
      ((isBoundedBilinearMap_apply.continuous.tendsto (φ, u)).comp (hzf.prodMk_nhds hz_lim))
      (((continuous_const.mul hf_lip.continuous).tendsto u).comp hz_lim |>.congr fun n ↦
        (hdiff (z n) (hz_diff n)).symm)
  have himg : L (innerSL ℝ ξ) ∈ L '' convexHull ℝ (VariationalAnalysis.bouligandJacobian f u) :=
    ⟨innerSL ℝ ξ, hξ_cj, rfl⟩
  rw [L.image_convexHull] at himg
  exact mem_singleton_iff.1 (convexHull_min hB (convex_singleton _) himg)

private lemma mat_add {L : ℕ} {dims : Fin (L + 1) → ℕ} (W₁ W₂ : FFWeights dims) (l : Fin L) :
    (W₁ + W₂).mat l = W₁.mat l + W₂.mat l := by ext r c; simp

private lemma mat_smul {L : ℕ} {dims : Fin (L + 1) → ℕ} (t : ℝ) (W : FFWeights dims) (l : Fin L) :
    (t • W).mat l = t • W.mat l := by ext r c; simp

private noncomputable def singleEntry {L : ℕ} {dims : Fin (L + 1) → ℕ} (l₀ : Fin L)
    (r₀ : Fin (dims l₀.succ)) (c₀ : Fin (dims l₀.castSucc)) : FFWeights dims :=
  FFWeights.ofMat fun s ↦ Matrix.of fun r c ↦
    if s = l₀ ∧ r.1 = r₀.1 ∧ c.1 = c₀.1 then (1 : ℝ) else 0

private lemma singleEntry_mat {L : ℕ} {dims : Fin (L + 1) → ℕ} (l₀ s : Fin L)
    (r₀ : Fin (dims l₀.succ)) (c₀ : Fin (dims l₀.castSucc))
    (r : Fin (dims s.succ)) (c : Fin (dims s.castSucc)) :
    (singleEntry l₀ r₀ c₀).mat s r c =
      if s = l₀ ∧ r.1 = r₀.1 ∧ c.1 = c₀.1 then (1 : ℝ) else 0 := by
  rw [singleEntry, FFWeights.mat_ofMat, Matrix.of_apply]

private lemma grad_mat_eq_of_hasDerivAt {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    {f : FFWeights dims → ℝ} {W : FFWeights dims} (hf : DifferentiableAt ℝ f W)
    (l₀ : Fin (m + 2)) (r₀ : Fin (dims l₀.succ)) (c₀ : Fin (dims l₀.castSucc)) {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ f (W + t • singleEntry l₀ r₀ c₀)) d 0) :
    (gradient f W).mat l₀ r₀ c₀ = d := by
  let E : FFWeights dims := singleEntry l₀ r₀ c₀
  have hlhs : HasDerivAt (fun t : ℝ ↦ f (W + t • E)) ⟪gradient f W, E⟫_ℝ 0 := by
    have hfd : HasFDerivAt f (innerSL ℝ (gradient f W)) (W + (0 : ℝ) • E) := by
      rw [zero_smul, add_zero]; exact hasGradientAt_iff_hasFDerivAt.1 hf.hasGradientAt
    have hline : HasDerivAt (fun t : ℝ ↦ W + t • E) E 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const E).const_add W
    simpa only [Function.comp_def, innerSL_apply_apply] using hfd.comp_hasDerivAt 0 hline
  rw [← hlhs.unique hd, FFWeights.inner_eq, Finset.sum_eq_single l₀
    (fun s _ hs ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [singleEntry_mat]; simp [hs]) (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single r₀ (fun r _ hr ↦ Finset.sum_eq_zero fun _ _ ↦ by
      rw [singleEntry_mat]; simp [show r.1 ≠ r₀.1 from fun h ↦ hr (Fin.ext h)])
      (fun h ↦ (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single c₀ (fun c _ hc ↦ by
      rw [singleEntry_mat]; simp [show c.1 ≠ c₀.1 from fun h ↦ hc (Fin.ext h)])
      (fun h ↦ (h (Finset.mem_univ _)).elim), singleEntry_mat]
  simp

private lemma contDiff_ofLp_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {f : E → ES d} (hf : ContDiff ℝ 1 f) (i : Fin d) :
    ContDiff ℝ 1 (fun w ↦ (f w).ofLp i) :=
  ((ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap).contDiff.comp hf

private lemma contDiff_ffWeights_mat_entry {L : ℕ} {dims : Fin (L + 1) → ℕ} (l : Fin L)
    (r : Fin (dims l.succ)) (c : Fin (dims l.castSucc)) :
    ContDiff ℝ 1 (fun W : FFWeights dims ↦ W.mat l r c) := by
  let cleW := PiLp.continuousLinearEquiv 2 ℝ
    (fun l' : Fin L ↦ EuclideanSpace ℝ (Fin (dims l'.succ) × Fin (dims l'.castSucc)))
  let cleM := PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (dims l.succ) × Fin (dims l.castSucc) ↦ ℝ)
  let clm : FFWeights dims →L[ℝ] ℝ := (ContinuousLinearMap.proj (r, c)).comp
    (cleM.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj l).comp cleW.toContinuousLinearMap))
  exact (show (fun W : FFWeights dims ↦ W.mat l r c) = clm from
    funext fun W ↦ FFWeights.mat_apply W l r c) ▸ clm.contDiff

private noncomputable def ffHiddenActLin {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (d : ∀ l : Fin (m + 1), Fin (dims l.castSucc.succ) → ℝ)
    (W : FFWeights dims) (x : ES (dims 0)) : ∀ k : Fin (m + 2), ES (dims k.castSucc) :=
  Fin.induction x (fun k prev ↦
    WithLp.toLp 2 fun r ↦ d k r * (matVec (W.mat k.castSucc) prev).ofLp r)

private lemma ffHiddenActLin_zero {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (d : ∀ l : Fin (m + 1), Fin (dims l.castSucc.succ) → ℝ)
    (W : FFWeights dims) (x : ES (dims 0)) :
    ffHiddenActLin d W x 0 = x := by
  rw [ffHiddenActLin]; exact Fin.induction_zero _ _

private lemma ffHiddenActLin_succ {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (d : ∀ l : Fin (m + 1), Fin (dims l.castSucc.succ) → ℝ)
    (W : FFWeights dims) (x : ES (dims 0)) (k : Fin (m + 1)) :
    ffHiddenActLin d W x k.succ =
      WithLp.toLp 2 fun r ↦
        d k r * (matVec (W.mat k.castSucc) (ffHiddenActLin d W x k.castSucc)).ofLp r := by
  rw [ffHiddenActLin]; exact Fin.induction_succ _ _ k

private lemma contDiff_ffHiddenActLin {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (d : ∀ l : Fin (m + 1), Fin (dims l.castSucc.succ) → ℝ) (x : ES (dims 0)) :
    ∀ k : Fin (m + 2), ContDiff ℝ 1 (fun W : FFWeights dims ↦ ffHiddenActLin d W x k) :=
  Fin.induction
    (by rw [show (fun W : FFWeights dims ↦ ffHiddenActLin d W x 0) = fun _ ↦ x from
          funext fun W ↦ ffHiddenActLin_zero d W x]
        exact contDiff_const)
    fun k ih ↦ by
      rw [show (fun W : FFWeights dims ↦ ffHiddenActLin d W x k.succ) = fun W ↦
          WithLp.toLp 2 fun r ↦
            d k r * (matVec (W.mat k.castSucc) (ffHiddenActLin d W x k.castSucc)).ofLp r from
        funext fun W ↦ ffHiddenActLin_succ d W x k]
      refine (PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin (dims k.castSucc.succ) ↦ ℝ)).symm.contDiff.comp
        (contDiff_pi.mpr fun r ↦ ?_)
      simp only [matVec_ofLp, Matrix.mulVec, dotProduct]
      exact contDiff_const.mul (ContDiff.sum fun c _ ↦
        (contDiff_ffWeights_mat_entry k.castSucc r c).mul (contDiff_ofLp_coord ih c))

private noncomputable def ffNetLin {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (d : ∀ l : Fin (m + 1), Fin (dims l.castSucc.succ) → ℝ)
    (W : FFWeights dims) (x : ES (dims 0)) : ℝ :=
  ∑ r, (matVec (W.mat (Fin.last (m + 1))) (ffHiddenActLin d W x (Fin.last (m + 1)))).ofLp r

private lemma contDiff_ffNetLin {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (d : ∀ l : Fin (m + 1), Fin (dims l.castSucc.succ) → ℝ) (x : ES (dims 0)) :
    ContDiff ℝ 1 (fun W : FFWeights dims ↦ ffNetLin d W x) := by
  simp only [ffNetLin, matVec_ofLp, Matrix.mulVec, dotProduct]
  exact ContDiff.sum fun r _ ↦ ContDiff.sum fun c _ ↦
    (contDiff_ffWeights_mat_entry (Fin.last (m + 1)) r c).mul
      (contDiff_ofLp_coord (contDiff_ffHiddenActLin d x (Fin.last (m + 1))) c)

private lemma ffHiddenAct_zero_input {L : ℕ} (α : ℝ) {dims : Fin (L + 1) → ℕ}
    (W : FFWeights dims) : ∀ l : Fin (L + 1), ffHiddenAct (leakyReLU α) W 0 l = 0 :=
  Fin.induction (ffHiddenAct_zero _ W 0) fun l ih ↦ by
    rw [ffHiddenAct_succ, ih]; ext r; simp [matVec_ofLp, Matrix.mulVec, dotProduct]

private lemma ffNet_zero_input {m : ℕ} (α : ℝ) {dims : Fin (m + 1 + 1) → ℕ}
    (W : FFWeights dims) : ffNet (leakyReLU α) W 0 = 0 := by
  rw [ffNet_succ]; refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [ffPreAct_def, ffHiddenAct_zero_input]; simp [matVec_ofLp, Matrix.mulVec, dotProduct]

private lemma ffHiddenAct_zero_from_one {m : ℕ} (α : ℝ) {dims : Fin (m + 2 + 1) → ℕ}
    (W : FFWeights dims) (x : ES (dims 0))
    (h1 : ffHiddenAct (leakyReLU α) W x 1 = 0) :
    ∀ l : Fin (m + 2 + 1), 1 ≤ l.1 → ffHiddenAct (leakyReLU α) W x l = 0 :=
  Fin.induction (fun h ↦ by simp at h) fun l ih hl ↦ by
    simp only [Fin.val_succ] at hl
    rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hl) with h0 | hpos
    · have hl0 : l = 0 := Fin.ext h0.symm; subst hl0; exact h1
    · rw [ffHiddenAct_succ, ih hpos]; ext r; simp [matVec_ofLp, Matrix.mulVec, dotProduct]

private lemma iterate_leakyReLU_ne_zero (α : ℝ) (q : ℕ) {s : ℝ} (hs : s ≠ 0)
    (hnot : ¬(α = 0 ∧ s < 0)) : (leakyReLU α)^[q] s ≠ 0 := by
  cases q with
  | zero => simpa using hs
  | succ q =>
      rcases lt_or_gt_of_ne hs with hlt | hgt
      · rw [iterate_leakyReLU_of_nonpos α (q + 1) hlt.le]
        have hα : α ≠ 0 := fun h0 ↦ hnot ⟨h0, hlt⟩
        rcases lt_or_gt_of_ne hα with hαn | hαp
        · have hns : negSlope α (q + 1) < 0 := by
            simp only [negSlope, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hα,
              not_lt.2 hαn.le, Nat.add_sub_cancel]
            exact mul_neg_of_neg_of_pos hαn (posSlope_pos α q)
          exact mul_ne_zero hns.ne hlt.ne
        · have hns : 0 < negSlope α (q + 1) := by
            simp only [negSlope, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hα, hαp]
            exact pow_pos (lt_min zero_lt_one hαp) (q + 1)
          exact mul_ne_zero hns.ne' hlt.ne
      · rw [iterate_leakyReLU_of_nonneg α (q + 1) hgt.le]
        exact mul_ne_zero (posSlope_pos α (q + 1)).ne' hgt.ne'

private lemma deriv_iterate_leakyReLU_mul_pos (α : ℝ) (q : ℕ) {g s : ℝ} (hg : 0 < g)
    (hs : s ≠ 0) :
    deriv ((leakyReLU α)^[q]) (g * s) = deriv ((leakyReLU α)^[q]) s := by
  rw [(hasDerivAt_iterate_leakyReLU_ne_zero α q (mul_ne_zero hg.ne' hs)).deriv,
    (hasDerivAt_iterate_leakyReLU_ne_zero α q hs).deriv]
  simp [mul_pos_iff_of_pos_left hg]

private lemma deriv_iterate_leakyReLU_comp_one (α : ℝ) (q : ℕ) {s : ℝ} (hs : s ≠ 0)
    (hnot : ¬(α = 0 ∧ s < 0)) :
    deriv ((leakyReLU α)^[q]) (leakyReLU α s) * deriv (leakyReLU α) s =
      deriv ((leakyReLU α)^[q + 1]) s := by
  have h1 : HasDerivAt (leakyReLU α) (deriv (leakyReLU α) s) s := by
    simpa using (hasDerivAt_iterate_leakyReLU_ne_zero α 1 hs).congr_deriv
      (hasDerivAt_iterate_leakyReLU_ne_zero α 1 hs).deriv.symm
  have hs1 : leakyReLU α s ≠ 0 := by
    simpa using iterate_leakyReLU_ne_zero α 1 hs hnot
  have hq : HasDerivAt ((leakyReLU α)^[q]) (deriv ((leakyReLU α)^[q]) (leakyReLU α s))
      (leakyReLU α s) :=
    (hasDerivAt_iterate_leakyReLU_ne_zero α q hs1).congr_deriv
      (hasDerivAt_iterate_leakyReLU_ne_zero α q hs1).deriv.symm
  have hsucc : HasDerivAt ((leakyReLU α)^[q + 1]) (deriv ((leakyReLU α)^[q + 1]) s) s :=
    (hasDerivAt_iterate_leakyReLU_ne_zero α (q + 1) hs).congr_deriv
      (hasDerivAt_iterate_leakyReLU_ne_zero α (q + 1) hs).deriv.symm
  have hcomp : HasDerivAt ((leakyReLU α)^[q + 1])
      (deriv ((leakyReLU α)^[q]) (leakyReLU α s) * deriv (leakyReLU α) s) s := by
    simpa [Function.iterate_succ_apply] using hq.comp s h1
  exact hcomp.unique hsucc

private lemma grad_reducedNCF_of_off_hyperplane {d n : ℕ} (α : ℝ) (numIter : ℕ)
    (X : Fin n → ES d) (y : ES n) {v : ES d} (hv : ∀ i : Fin n, X i ≠ 0 → ⟪v, X i⟫_ℝ ≠ 0) :
    DifferentiableAt ℝ (reducedNCF (leakyReLU α) numIter X y) v ∧
      ∀ c₀ : Fin d, (gradient (reducedNCF (leakyReLU α) numIter X y) v).ofLp c₀ =
        ∑ i : Fin n, y.ofLp i * deriv ((leakyReLU α)^[numIter]) ⟪X i, v⟫_ℝ * (X i).ofLp c₀ := by
  let gVec : ES d := WithLp.toLp 2 fun c₀ ↦
    ∑ i : Fin n, y.ofLp i * deriv ((leakyReLU α)^[numIter]) ⟪X i, v⟫_ℝ * (X i).ofLp c₀
  have hfd : HasFDerivAt (reducedNCF (leakyReLU α) numIter X y) (innerSL ℝ gVec) v := by
    rw [reducedNCF_def]
    have hsum : HasFDerivAt
        (fun u : ES d ↦ ∑ i : Fin n, y.ofLp i * (leakyReLU α)^[numIter] ⟪X i, u⟫_ℝ)
        (∑ i : Fin n,
          (y.ofLp i * deriv ((leakyReLU α)^[numIter]) ⟪X i, v⟫_ℝ) • innerSL ℝ (X i)) v := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      by_cases hXi : X i = 0
      · have h0 : (fun u : ES d ↦ (leakyReLU α)^[numIter] ⟪X i, u⟫_ℝ) = fun _ ↦ (0 : ℝ) := by
          ext u; simp [hXi, iterate_leakyReLU_zero]
        have hd0 : HasFDerivAt (fun u : ES d ↦ (leakyReLU α)^[numIter] ⟪X i, u⟫_ℝ)
            (0 : ES d →L[ℝ] ℝ) v := by
          rw [h0]; exact hasFDerivAt_const (0 : ℝ) v
        simpa [hXi] using hd0.const_mul (y.ofLp i)
      · have hiv : ⟪X i, v⟫_ℝ ≠ 0 := by rw [real_inner_comm]; exact hv i hXi
        have hd1 : HasDerivAt ((leakyReLU α)^[numIter])
            (deriv ((leakyReLU α)^[numIter]) ⟪X i, v⟫_ℝ) ⟪X i, v⟫_ℝ :=
          (hasDerivAt_iterate_leakyReLU_ne_zero α numIter hiv).congr_deriv
            (hasDerivAt_iterate_leakyReLU_ne_zero α numIter hiv).deriv.symm
        simpa [mul_smul] using
          (hd1.comp_hasFDerivAt v (innerSL ℝ (X i)).hasFDerivAt).const_mul (y.ofLp i)
    refine hsum.congr_fderiv ?_
    ext u
    simp only [sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, gVec]
    have hswap : (∑ c₀ : Fin d, u.ofLp c₀ *
          ∑ i : Fin n, y.ofLp i *
            deriv ((leakyReLU α)^[numIter]) (∑ c₁, v.ofLp c₁ * (X i).ofLp c₁) *
            (X i).ofLp c₀) =
        ∑ i : Fin n,
          y.ofLp i * deriv ((leakyReLU α)^[numIter]) (∑ c₁, v.ofLp c₁ * (X i).ofLp c₁) *
            ∑ c₀ : Fin d, u.ofLp c₀ * (X i).ofLp c₀ := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c₀ _ ↦ ?_; ring
    exact hswap.symm
  exact ⟨hfd.differentiableAt, fun c₀ ↦ by rw [(hasGradientAt_iff_hasFDerivAt.2 hfd).gradient]⟩

private lemma ffNet_rankOne_above_one {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 2)) = 1) (α : ℝ)
    (a' : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ))
    (b' : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc))
    (wBar' : ES (dims (Fin.last m).castSucc.succ))
    (hfac' : HasRankOneFactorization α a' b') (W : FFWeights dims) (x : ES (dims 0)) :
    ∀ (d : ℕ) (l : Fin (m + 1)), m - l.1 = d →
      (∀ k : Fin (m + 2), l.castSucc < k → W.mat k = (rankOneWeights a' b' wBar').mat k) →
      ffNet (leakyReLU α) W x = upperScale 1 a' b' wBar' l * (leakyReLU α)^[m - l.1]
        ⟪nextVec b' wBar' l, ffHiddenAct (leakyReLU α) W x l.castSucc.succ⟫_ℝ := by
  have hσ : polyLeakyReLU α 1 = leakyReLU α := funext (polyLeakyReLU_one_exp α)
  intro d; induction d with
  | zero =>
      intro l hd hab; have hl : l = Fin.last m := Fin.ext (by have := l.2; simp; omega); subst hl
      rw [ffNet_eq_dotProduct _ hOut, upperScale_last, Fin.val_last, Nat.sub_self,
        Function.iterate_zero, id_eq, one_mul, hab (Fin.last (m + 1)) (by simp [Fin.lt_def]),
        rankOneWeights_mat_last]
      change (∑ c, wBar'.ofLp c *
        (ffHiddenAct (leakyReLU α) W x (Fin.last m).castSucc.succ).ofLp c) =
        ⟪nextVec b' wBar' (Fin.last m),
          ffHiddenAct (leakyReLU α) W x (Fin.last m).castSucc.succ⟫_ℝ
      simp [nextVec_last, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  | succ d ih =>
      intro l hd hab
      refine l.lastCases (motive := fun l' ↦ m - l'.1 = d + 1 →
          (∀ k : Fin (m + 2), l'.castSucc < k → W.mat k = (rankOneWeights a' b' wBar').mat k) →
          ffNet (leakyReLU α) W x = upperScale 1 a' b' wBar' l' * (leakyReLU α)^[m - l'.1]
            ⟪nextVec b' wBar' l', ffHiddenAct (leakyReLU α) W x l'.castSucc.succ⟫_ℝ)
        (fun h0 ↦ by simp at h0) (fun k hk hab' ↦ ?_) hd hab
      have hk_sub : m - (k.succ).1 = d := by
        simp only [Fin.val_castSucc] at hk; simp only [Fin.val_succ]; omega
      rw [ih k.succ hk_sub fun k' hk' ↦ hab' k' (lt_trans (by simp [Fin.lt_def]) hk')]
      let v := ffHiddenAct (leakyReLU α) W x k.castSucc.castSucc.succ
      have hstep : ffHiddenAct (leakyReLU α) W x k.succ.castSucc.succ =
          leakyReLU α ⟪b' k.succ, v⟫_ℝ • a' k.succ := by
        rw [ffHiddenAct_succ, hab' k.succ.castSucc (by simp [Fin.lt_def]),
          rankOneWeights_mat_castSucc,
          show ffHiddenAct (leakyReLU α) W x k.succ.castSucc.castSucc = v from rfl,
          matVec_vecOuter]
        ext r; simp only [vecMap_ofLp, PiLp.smul_apply, smul_eq_mul]
        rw [mul_comm ⟪b' k.succ, v⟫_ℝ _, ← hσ, sigma_mul_a_of_factorization hfac' k.succ r,
          pow_one, mul_comm]
      rw [hstep, real_inner_smul_right, mul_comm (leakyReLU α ⟪b' k.succ, v⟫_ℝ) _]
      have hgam : ⟪nextVec b' wBar' k.succ, a' k.succ⟫_ℝ = gammaBar 1 a' b' wBar' k.succ := by
        rw [gammaBar_def]; congr 1; ext r; simp
      rw [hgam, ← hσ, iterate_sigma_mul_gammaBar (p := 1) wBar' hfac' k.succ (m - (k.succ).1)
        (fun hlast ↦ by rw [hlast]; simp)]
      simp only [one_pow, pow_one, hσ]
      have hpow1 : (gammaBar 1 a' b' wBar' k.succ) ^ (1 ^ (m - (k.succ).1)) =
          gammaBar 1 a' b' wBar' k.succ := by simp
      rw [← mul_assoc, ← hpow1, ← upperScale_castSucc]
      rw [show m - k.castSucc.1 = (m - (k.succ).1) + 1 by
          simp only [Fin.val_castSucc, Fin.val_succ]; have := k.2; omega,
        Function.iterate_succ_apply, nextVec_castSucc]

private lemma ffHiddenAct_perturb_le {L : ℕ} (σ : ℝ → ℝ) {dims : Fin (L + 1) → ℕ}
    (W : FFWeights dims) (l₀ : Fin L) (r₀ : Fin (dims l₀.succ)) (c₀ : Fin (dims l₀.castSucc))
    (t : ℝ) (x : ES (dims 0)) :
    ∀ k : Fin (L + 1), k.1 ≤ l₀.1 →
      ffHiddenAct σ (W + t • singleEntry l₀ r₀ c₀) x k = ffHiddenAct σ W x k := by
  refine Fin.induction (fun _ ↦ by simp) fun k ih hle ↦ ?_; simp only [Fin.val_succ] at hle
  rw [ffHiddenAct_succ, ffHiddenAct_succ, ih (by simp only [Fin.val_castSucc]; omega)]
  congr 2; rw [mat_add, mat_smul]; ext r c
  rw [Matrix.add_apply, Matrix.smul_apply, singleEntry_mat]
  simp [show k ≠ l₀ from fun h ↦ by have := congrArg Fin.val h; omega]

private lemma leakyReLU_add_near_ne_zero (α : ℝ) {z₀ : ℝ} (hz₀ : z₀ ≠ 0) (δ : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, leakyReLU α (z₀ + t * δ) =
      leakyReLU α z₀ + t * (deriv (leakyReLU α) z₀ * δ) := by
  have hd : deriv (leakyReLU α) z₀ = if 0 < z₀ then posSlope α 1 else negSlope α 1 :=
    (hasDerivAt_iterate_leakyReLU_ne_zero α 1 hz₀).deriv
  have hcont : ContinuousAt (fun t : ℝ ↦ z₀ + t * δ) 0 :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
  rcases lt_or_gt_of_ne hz₀ with hlt | hgt
  · have hmem : ∀ᶠ t : ℝ in 𝓝 0, z₀ + t * δ < 0 :=
      hcont.preimage_mem_nhds (Iio_mem_nhds (by simpa using hlt))
    have hns : negSlope α 1 = min 1 α := by
      simp only [negSlope, one_ne_zero, ↓reduceIte, pow_one, Nat.sub_self, pow_zero, mul_one]
      rcases lt_trichotomy α 0 with hα | rfl | hα
      · rw [ite_eq_right hα.ne, ite_eq_right (not_lt.2 hα.le), min_eq_right (by linarith)]
      · simp
      · rw [ite_eq_right hα.ne', ite_eq_left hα]
    filter_upwards [hmem] with t ht
    rw [leakyReLU_of_nonpos α ht.le, leakyReLU_of_nonpos α hlt.le, hd,
      ite_eq_right (not_lt.2 hlt.le), hns]
    ring
  · have hmem : ∀ᶠ t : ℝ in 𝓝 0, 0 < z₀ + t * δ :=
      hcont.preimage_mem_nhds (Ioi_mem_nhds (by simpa using hgt))
    filter_upwards [hmem] with t ht
    rw [leakyReLU_of_nonneg α ht.le, leakyReLU_of_nonneg α hgt.le, hd, ite_eq_left hgt]
    simp [posSlope]; ring

/-- Perturbed rank-one input/hidden row vectors `b'` with `b' 0 = v` and `b' (j + 1) = a' j`. -/
noncomputable def perturbedB {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (a' : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (v : EuclideanSpace ℝ (Fin (dims 0))) :
    ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)) :=
  Fin.cases (motive := fun l : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    v (fun j : Fin m ↦ a' j.castSucc)

@[simp]
theorem perturbedB_zero {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (a' : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (v : EuclideanSpace ℝ (Fin (dims 0))) :
    perturbedB a' v 0 = v := Fin.cases_zero

@[simp]
theorem perturbedB_succ {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (a' : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (v : EuclideanSpace ℝ (Fin (dims 0))) (j : Fin m) :
    perturbedB a' v j.succ = a' j.castSucc := Fin.cases_succ j

/-- Perturbed rank-one top-layer vector `(q / (m + 2)^(1/4)) • a' (Fin.last m)`. -/
noncomputable def perturbedWBar {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (a' : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ))) (q : ℝ) :
    EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ)) :=
  (q / (m + 2 : ℝ) ^ (1 / 4 : ℝ)) • a' (Fin.last m)

theorem perturbedWBar_def {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (a' : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ))) (q : ℝ) :
    perturbedWBar a' q = (q / (m + 2 : ℝ) ^ (1 / 4 : ℝ)) • a' (Fin.last m) := by rfl

/-- Differentiability and exact layerwise gradient formulas for `ffNCF (leakyReLU α) X y` at
a strictly positive perturbed rank-one point
`rankOneWeights a' (perturbedB a' v) (perturbedWBar a' q)`
whose input direction `v` lies off all nonzero sample kink hyperplanes. -/
theorem perturbed_rankOne_hasGradientAt {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 2)) = 1)
    (hdims : ∀ l : Fin (m + 1), 0 < dims l.castSucc.succ)
    (α : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin (dims 0))) (y : EuclideanSpace ℝ (Fin n))
    (a' : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (ha'_pos : ∀ l : Fin (m + 1), ∀ r : Fin (dims l.castSucc.succ), 0 < (a' l).ofLp r)
    (v : EuclideanSpace ℝ (Fin (dims 0)))
    (hv : ∀ i : Fin n, X i ≠ 0 → ⟪v, X i⟫_ℝ ≠ 0)
    {q : ℝ} (hq : q = 1 ∨ q = -1) :
    DifferentiableAt ℝ (ffNCF (leakyReLU α) X y)
        (rankOneWeights a' (perturbedB a' v) (perturbedWBar a' q)) ∧
      (∀ (r₀ : Fin (dims (0 : Fin (m + 1)).castSucc.succ))
          (c₀ : Fin (dims (0 : Fin (m + 1)).castSucc.castSucc)),
        (gradient (ffNCF (leakyReLU α) X y)
            (rankOneWeights a' (perturbedB a' v) (perturbedWBar a' q))).mat
            (0 : Fin (m + 1)).castSucc r₀ c₀ =
          upperScale 1 a' (perturbedB a' v) (perturbedWBar a' q) 0 *
            (nextVec (perturbedB a' v) (perturbedWBar a' q) 0).ofLp r₀ *
            (gradient (reducedNCF (leakyReLU α) (m + 1) X y) v).ofLp c₀) ∧
      (∀ (j : Fin m) (r₀ : Fin (dims j.succ.castSucc.succ))
          (c₀ : Fin (dims j.succ.castSucc.castSucc)),
        (gradient (ffNCF (leakyReLU α) X y)
            (rankOneWeights a' (perturbedB a' v) (perturbedWBar a' q))).mat
            j.succ.castSucc r₀ c₀ =
          upperScale 1 a' (perturbedB a' v) (perturbedWBar a' q) j.succ *
            lowerScale 1 a' (perturbedB a' v) (perturbedWBar a' q) j.castSucc *
            (nextVec (perturbedB a' v) (perturbedWBar a' q) j.succ).ofLp r₀ *
            reducedNCF (leakyReLU α) (m + 1) X y v * (a' j.castSucc).ofLp c₀) ∧
      (∀ (r₀ : Fin (dims (Fin.last (m + 1)).succ))
          (c₀ : Fin (dims (Fin.last (m + 1)).castSucc)),
        (gradient (ffNCF (leakyReLU α) X y)
            (rankOneWeights a' (perturbedB a' v) (perturbedWBar a' q))).mat
            (Fin.last (m + 1)) r₀ c₀ =
          lowerScale 1 a' (perturbedB a' v) (perturbedWBar a' q) (Fin.last m) *
            reducedNCF (leakyReLU α) (m + 1) X y v * (a' (Fin.last m)).ofLp c₀) := by
  let b' := perturbedB a' v
  let wBar' := perturbedWBar a' q
  let W' := rankOneWeights a' b' wBar'
  have hb'_zero : b' 0 = v := perturbedB_zero a' v
  have hb'_succ (j : Fin m) : b' j.succ = a' j.castSucc := perturbedB_succ a' v j
  have ha'_nn : ∀ l : Fin (m + 1), VecNonneg (a' l) :=
    fun l ↦ vecNonneg_iff.2 fun r ↦ (ha'_pos l r).le
  have hfac' : HasRankOneFactorization α a' b' :=
    (hasRankOneFactorization_iff α a' b').2
      (Or.inr ⟨ha'_nn, fun j ↦ hb'_succ j ▸ ha'_nn j.castSucc⟩)
  have hσ : polyLeakyReLU α 1 = leakyReLU α := funext (polyLeakyReLU_one_exp α)
  have ha'_norm_pos (l : Fin (m + 1)) : 0 < ‖a' l‖ ^ 2 := by
    let r₀ : Fin (dims l.castSucc.succ) := ⟨0, hdims l⟩
    exact lt_of_lt_of_le (sq_pos_of_pos (ha'_pos l r₀))
      (by rw [EuclideanSpace.norm_sq_eq]
          have hle : ‖(a' l).ofLp r₀‖ ^ 2 ≤ ∑ r, ‖(a' l).ofLp r‖ ^ 2 :=
            Finset.single_le_sum (f := fun r ↦ ‖(a' l).ofLp r‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r₀)
          rwa [Real.norm_eq_abs, sq_abs] at hle)
  have hgam_pos (j : Fin m) : 0 < gammaBar 1 a' b' wBar' j.castSucc := by
    rw [gammaBar_def, nextVec_castSucc, hb'_succ j]
    have hvp : vecPow 1 (a' j.castSucc) = a' j.castSucc := by ext r; simp
    rw [hvp, real_inner_self_eq_norm_sq]; exact ha'_norm_pos j.castSucc
  have hgam_ne (l : Fin (m + 1)) : gammaBar 1 a' b' wBar' l ≠ 0 := by
    refine l.lastCases ?_ (fun j ↦ (hgam_pos j).ne')
    rw [gammaBar_def, nextVec_last]
    have hvp : vecPow 1 (a' (Fin.last m)) = a' (Fin.last m) := by ext r; simp
    rw [hvp]; change ⟪(q / (m + 2 : ℝ) ^ (1 / 4 : ℝ)) • a' (Fin.last m), a' (Fin.last m)⟫_ℝ ≠ 0
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hq_ne : q ≠ 0 := by rcases hq with rfl | rfl <;> norm_num
    exact mul_ne_zero (div_ne_zero hq_ne (by positivity)) (ha'_norm_pos (Fin.last m)).ne'
  have hls_pos : ∀ l : Fin (m + 1), 0 < lowerScale 1 a' b' wBar' l :=
    Fin.induction (by simp [lowerScale_zero]) fun j ih ↦ by
      rw [lowerScale_succ, pow_one]; exact mul_pos ih (hgam_pos j)
  have hact_rank (x : ES (dims 0)) (l : Fin (m + 1)) :
      ffHiddenAct (leakyReLU α) W' x l.castSucc.succ =
        (lowerScale 1 a' b' wBar' l * (leakyReLU α)^[l.1 + 1] ⟪v, x⟫_ℝ) • a' l := by
    have h1 := ffHiddenAct_rankOne (p := 1) wBar' hfac' x l
    rw [hσ, hb'_zero] at h1
    change ffHiddenAct (leakyReLU α) (rankOneWeights a' b' wBar') x l.castSucc.succ = _
    rw [h1]; congr 1; ext r; simp [vecPow_ofLp]
  have hinner_b (x : ES (dims 0)) (l : Fin (m + 1)) :
      ⟪b' l, ffHiddenAct (leakyReLU α) W' x l.castSucc.castSucc⟫_ℝ =
        lowerScale 1 a' b' wBar' l * (leakyReLU α)^[l.1] ⟪v, x⟫_ℝ := by
    refine l.cases ?_ (fun j ↦ ?_)
    · change ⟪b' 0, ffHiddenAct (leakyReLU α) W' x 0⟫_ℝ = _
      rw [ffHiddenAct_zero, hb'_zero, lowerScale_zero, Fin.val_zero, Function.iterate_zero,
        id_eq, one_mul]; rfl
    · change ⟪b' j.succ, ffHiddenAct (leakyReLU α) W' x j.castSucc.castSucc.succ⟫_ℝ = _
      rw [hact_rank x j.castSucc, hb'_succ j, real_inner_smul_right, real_inner_self_eq_norm_sq,
        lowerScale_succ, pow_one, gammaBar_def, nextVec_castSucc, hb'_succ j,
        show vecPow 1 (a' j.castSucc) = a' j.castSucc by ext r; simp, real_inner_self_eq_norm_sq]
      simp only [Fin.val_castSucc, Fin.val_succ]; ring
  have hnet_ev_zero (i : Fin n) (hcase : X i = 0 ∨ (X i ≠ 0 ∧ α = 0 ∧ ⟪v, X i⟫_ℝ < 0)) :
      (fun W : FFWeights dims ↦ ffNet (leakyReLU α) W (X i)) =ᶠ[𝓝 W'] 0 := by
    rcases hcase with hXi | ⟨_, rfl, hlt⟩
    · refine .of_forall fun W ↦ ?_; rw [hXi]; exact ffNet_zero_input α W
    · have hcont : Continuous (fun W : FFWeights dims ↦ ffPreAct (leakyReLU 0) W (X i) 0) :=
        (locallyLipschitz_ffPreAct (locallyLipschitz_leakyReLU 0) (X i) 0).continuous
      have hopen : IsOpen {W : FFWeights dims |
          ∀ r : Fin (dims (0 : Fin (m + 2)).succ),
            (ffPreAct (leakyReLU 0) W (X i) 0).ofLp r < 0} := by
        rw [show {W : FFWeights dims | ∀ r, (ffPreAct (leakyReLU 0) W (X i) 0).ofLp r < 0} =
            ⋂ r, (fun W ↦ (ffPreAct (leakyReLU 0) W (X i) 0).ofLp r) ⁻¹' Iio 0 by ext; simp]
        exact isOpen_iInter_of_finite fun r ↦
          isOpen_Iio.preimage ((continuous_apply r).comp ((PiLp.continuous_ofLp 2 _).comp hcont))
      have hW'_mem : ∀ r : Fin (dims (0 : Fin (m + 2)).succ),
          (ffPreAct (leakyReLU 0) W' (X i) 0).ofLp r < 0 := fun r ↦ by
        let r' : Fin (dims (0 : Fin (m + 1)).castSucc.succ) := r
        have h0act : ffHiddenAct (leakyReLU 0) W' (X i) (0 : Fin (m + 1)).castSucc.castSucc =
            (X i : ES (dims 0)) := ffHiddenAct_zero _ _ _
        change (ffPreAct (leakyReLU 0) W' (X i) (0 : Fin (m + 1)).castSucc).ofLp r' < 0
        rw [ffPreAct_def, h0act, rankOneWeights_mat_castSucc]
        have hmv := congrArg (fun u : ES (dims (0 : Fin (m + 1)).castSucc.succ) ↦ u.ofLp r')
          (matVec_vecOuter (a' 0) (b' 0) (X i))
        rw [hmv, PiLp.smul_apply, smul_eq_mul, hb'_zero]
        exact mul_neg_of_neg_of_pos hlt (ha'_pos 0 r')
      filter_upwards [hopen.mem_nhds hW'_mem] with W hW
      have h1 : ffHiddenAct (leakyReLU 0) W (X i) 1 = 0 := by
        change ffHiddenAct (leakyReLU 0) W (X i) (0 : Fin (m + 2)).succ = 0
        rw [ffHiddenAct_succ, ← ffPreAct_def]; ext r
        rw [vecMap_ofLp, leakyReLU_of_nonpos 0 (hW r).le, min_eq_right zero_le_one, zero_mul,
          PiLp.zero_apply]
      rw [ffNet_succ]; refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [ffPreAct_def, ffHiddenAct_zero_from_one 0 W (X i) h1 _ (by simp)]
      simp [matVec_ofLp, Matrix.mulVec, dotProduct]
  have hdiff_W' : DifferentiableAt ℝ (ffNCF (leakyReLU α) X y) W' := by
    rw [ffNCF_def]; refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    refine (DifferentiableAt.const_mul ?_ (y.ofLp i))
    by_cases hcase : X i = 0 ∨ (X i ≠ 0 ∧ α = 0 ∧ ⟪v, X i⟫_ℝ < 0)
    · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq (hnet_ev_zero i hcase)
    · push Not at hcase
      have hXi : X i ≠ 0 := hcase.1
      have hnot : ¬(α = 0 ∧ ⟪v, X i⟫_ℝ < 0) := fun ⟨hα0, hlt⟩ ↦ not_le_of_gt hlt (hcase.2 hXi hα0)
      have hv_ne : ⟪v, X i⟫_ℝ ≠ 0 := hv i hXi
      have hpre_ne (l : Fin (m + 1)) (r : Fin (dims l.castSucc.succ)) :
          (ffPreAct (leakyReLU α) W' (X i) l.castSucc).ofLp r ≠ 0 := by
        rw [ffPreAct_def, rankOneWeights_mat_castSucc, matVec_vecOuter, PiLp.smul_apply,
          smul_eq_mul, hinner_b (X i) l]
        exact mul_ne_zero (mul_ne_zero (hls_pos l).ne'
          (iterate_leakyReLU_ne_zero α l.1 hv_ne hnot)) (ha'_pos l r).ne'
      let d_i : ∀ l : Fin (m + 1), Fin (dims l.castSucc.succ) → ℝ := fun l r ↦
        if 0 < (ffPreAct (leakyReLU α) W' (X i) l.castSucc).ofLp r then max 1 α else min 1 α
      let U_i : Set (FFWeights dims) :=
        ⋂ (l : Fin (m + 1)) (r : Fin (dims l.castSucc.succ)),
          if 0 < (ffPreAct (leakyReLU α) W' (X i) l.castSucc).ofLp r
          then (fun W ↦ (ffPreAct (leakyReLU α) W (X i) l.castSucc).ofLp r) ⁻¹' Ioi 0
          else (fun W ↦ (ffPreAct (leakyReLU α) W (X i) l.castSucc).ofLp r) ⁻¹' Iio 0
      have hU_open : IsOpen U_i := isOpen_iInter_of_finite fun l ↦
        isOpen_iInter_of_finite fun r ↦ by
          have hc : Continuous (fun W : FFWeights dims ↦
              (ffPreAct (leakyReLU α) W (X i) l.castSucc).ofLp r) :=
            (continuous_apply r).comp ((PiLp.continuous_ofLp 2 _).comp
              (locallyLipschitz_ffPreAct (locallyLipschitz_leakyReLU α) (X i)
                l.castSucc).continuous)
          split_ifs
          · exact isOpen_Ioi.preimage hc
          · exact isOpen_Iio.preimage hc
      have hW'_U : W' ∈ U_i := by
        simp only [U_i, mem_iInter]; intro l r; split_ifs with hpos
        · exact hpos
        · exact lt_of_le_of_ne (le_of_not_gt hpos) (hpre_ne l r)
      have heq_lin : (fun W : FFWeights dims ↦ ffNet (leakyReLU α) W (X i)) =ᶠ[𝓝 W']
          fun W ↦ ffNetLin d_i W (X i) := by
        filter_upwards [hU_open.mem_nhds hW'_U] with W hW
        have hact_eq : ∀ k : Fin (m + 2),
            ffHiddenAct (leakyReLU α) W (X i) k.castSucc = ffHiddenActLin d_i W (X i) k :=
          Fin.induction
            (by rw [ffHiddenActLin_zero]; exact ffHiddenAct_zero _ W (X i))
            fun k ih ↦ by
              rw [ffHiddenActLin_succ]
              change ffHiddenAct (leakyReLU α) W (X i) k.castSucc.succ = _
              rw [ffHiddenAct_succ, ← ffPreAct_def]
              ext r; simp only [vecMap_ofLp, ffPreAct_def, ih]
              have hmem := mem_iInter.1 (mem_iInter.1 hW k) r
              dsimp only [d_i] at hmem ⊢
              split_ifs at hmem ⊢ with hpos
              · rw [mem_preimage, mem_Ioi, ffPreAct_def, ih] at hmem
                exact leakyReLU_of_nonneg α hmem.le
              · rw [mem_preimage, mem_Iio, ffPreAct_def, ih] at hmem
                exact leakyReLU_of_nonpos α hmem.le
        rw [ffNet_succ, ffNetLin]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [ffPreAct_def, hact_eq (Fin.last (m + 1))]
      exact ((contDiff_ffNetLin d_i (X i)).differentiable one_ne_zero W').congr_of_eventuallyEq
        heq_lin
  have htend (E : FFWeights dims) : Tendsto (fun t : ℝ ↦ W' + t • E) (𝓝 0) (𝓝 W') := by
    have hct : Continuous (fun t : ℝ ↦ W' + t • E) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using hct.tendsto (0 : ℝ)
  have hderiv_pert (l : Fin (m + 1)) (r₀ : Fin (dims l.castSucc.succ))
      (c₀ : Fin (dims l.castSucc.castSucc)) (i : Fin n)
      (hXi : X i ≠ 0) (hnot : ¬(α = 0 ∧ ⟪v, X i⟫_ℝ < 0)) :
      HasDerivAt
        (fun t : ℝ ↦ ffNet (leakyReLU α) (W' + t • singleEntry l.castSucc r₀ c₀) (X i))
        (upperScale 1 a' b' wBar' l *
          deriv ((leakyReLU α)^[m - l.1]) (gammaBar 1 a' b' wBar' l *
            leakyReLU α (lowerScale 1 a' b' wBar' l * (leakyReLU α)^[l.1] ⟪v, X i⟫_ℝ)) *
          ((nextVec b' wBar' l).ofLp r₀ *
            deriv (leakyReLU α) (lowerScale 1 a' b' wBar' l * (leakyReLU α)^[l.1] ⟪v, X i⟫_ℝ) *
            (ffHiddenAct (leakyReLU α) W' (X i) l.castSucc.castSucc).ofLp c₀)) 0 := by
    let E := singleEntry l.castSucc r₀ c₀
    let u_i := ffHiddenAct (leakyReLU α) W' (X i) l.castSucc.castSucc
    let z_i := lowerScale 1 a' b' wBar' l * (leakyReLU α)^[l.1] ⟪v, X i⟫_ℝ
    have hz_ne : z_i ≠ 0 := mul_ne_zero (hls_pos l).ne'
      (iterate_leakyReLU_ne_zero α l.1 (hv i hXi) hnot)
    have hnet_eq (t : ℝ) : ffNet (leakyReLU α) (W' + t • E) (X i) =
        upperScale 1 a' b' wBar' l * (leakyReLU α)^[m - l.1]
          ⟪nextVec b' wBar' l, ffHiddenAct (leakyReLU α) (W' + t • E) (X i) l.castSucc.succ⟫_ℝ :=
      ffNet_rankOne_above_one hOut α a' b' wBar' hfac' (W' + t • E) (X i) (m - l.1) l rfl
        fun k hk ↦ by
          rw [mat_add, mat_smul]; ext r c
          rw [Matrix.add_apply, Matrix.smul_apply, singleEntry_mat,
            ite_eq_right (fun h ↦ (ne_of_gt hk) h.1), smul_zero, add_zero]
    have hinner_ev : (fun t : ℝ ↦
        ⟪nextVec b' wBar' l,
          ffHiddenAct (leakyReLU α) (W' + t • E) (X i) l.castSucc.succ⟫_ℝ) =ᶠ[𝓝 0]
        fun t ↦ gammaBar 1 a' b' wBar' l * leakyReLU α z_i +
          t * ((nextVec b' wBar' l).ofLp r₀ * deriv (leakyReLU α) z_i * u_i.ofLp c₀) := by
      filter_upwards [leakyReLU_add_near_ne_zero α
        (mul_ne_zero (ha'_pos l r₀).ne' hz_ne) (u_i.ofLp c₀)] with t ht
      rw [ffHiddenAct_succ, ffHiddenAct_perturb_le (leakyReLU α) W' l.castSucc r₀ c₀ t (X i)
        l.castSucc.castSucc (by simp), EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have hcoord (r : Fin (dims l.castSucc.succ)) :
          (vecMap (leakyReLU α) (matVec ((W' + t • E).mat l.castSucc) u_i)).ofLp r =
            leakyReLU α ((a' l).ofLp r * z_i + if r = r₀ then t * u_i.ofLp c₀ else 0) := by
        rw [vecMap_ofLp]; congr 1
        rw [matVec_ofLp, Matrix.mulVec, dotProduct]
        have hrow (c : Fin (dims l.castSucc.castSucc)) :
            (W' + t • E).mat l.castSucc r c =
              (a' l).ofLp r * (b' l).ofLp c + if r = r₀ ∧ c = c₀ then t else 0 := by
          rw [mat_add, mat_smul, Matrix.add_apply, Matrix.smul_apply, rankOneWeights_mat_castSucc,
            vecOuter_apply, singleEntry_mat, smul_eq_mul]
          by_cases hrc : r = r₀ ∧ c = c₀
          · rcases hrc with ⟨rfl, rfl⟩; simp
          · simp [hrc, show ¬(r.1 = r₀.1 ∧ c.1 = c₀.1) from
              fun h ↦ hrc ⟨Fin.ext h.1, Fin.ext h.2⟩]
        simp_rw [hrow, add_mul, Finset.sum_add_distrib]; congr 1
        · have hb_dot : (∑ c, (a' l).ofLp r * (b' l).ofLp c * u_i.ofLp c) =
              (a' l).ofLp r * ⟪b' l, u_i⟫_ℝ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_; simp only [star_trivial]; ring
          rw [hb_dot, hinner_b (X i) l]
        · by_cases hr : r = r₀ <;> simp [hr]
      have hsum_split : (∑ r, (vecMap (leakyReLU α)
            (matVec ((W' + t • E).mat l.castSucc) u_i)).ofLp r *
            star (nextVec b' wBar' l).ofLp r) =
          (∑ r, (nextVec b' wBar' l).ofLp r * ((a' l).ofLp r * leakyReLU α z_i)) +
            t * ((nextVec b' wBar' l).ofLp r₀ * deriv (leakyReLU α) z_i * u_i.ofLp c₀) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
        have hr₀_eq : (vecMap (leakyReLU α)
              (matVec ((W' + t • E).mat l.castSucc) u_i)).ofLp r₀ *
              star (nextVec b' wBar' l).ofLp r₀ =
            (nextVec b' wBar' l).ofLp r₀ * ((a' l).ofLp r₀ * leakyReLU α z_i) +
              t * ((nextVec b' wBar' l).ofLp r₀ * deriv (leakyReLU α) z_i * u_i.ofLp c₀) := by
          have hd_r₀ : deriv (leakyReLU α) ((a' l).ofLp r₀ * z_i) = deriv (leakyReLU α) z_i := by
            simpa using deriv_iterate_leakyReLU_mul_pos α 1 (ha'_pos l r₀) hz_ne
          rw [star_trivial, hcoord r₀, ite_eq_left rfl, ht, hd_r₀,
            leakyReLU_smul_nonneg α (ha'_pos l r₀).le z_i]; ring
        have hrest : ∑ r ∈ Finset.univ.erase r₀, (vecMap (leakyReLU α)
              (matVec ((W' + t • E).mat l.castSucc) u_i)).ofLp r *
              star (nextVec b' wBar' l).ofLp r =
            ∑ r ∈ Finset.univ.erase r₀,
              (nextVec b' wBar' l).ofLp r * ((a' l).ofLp r * leakyReLU α z_i) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          rw [star_trivial, hcoord r, ite_eq_right (Finset.ne_of_mem_erase hr), add_zero,
            leakyReLU_smul_nonneg α (ha'_pos l r).le z_i]; ring
        rw [hr₀_eq, hrest]; ring
      change (∑ r, (vecMap (leakyReLU α) (matVec ((W' + t • E).mat l.castSucc) u_i)).ofLp r *
        star (nextVec b' wBar' l).ofLp r) = _
      rw [hsum_split]; congr 1
      rw [gammaBar_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [star_trivial, vecPow_ofLp, pow_one]; ring
    have hlin_d : HasDerivAt
        (fun t : ℝ ↦ gammaBar 1 a' b' wBar' l * leakyReLU α z_i +
          t * ((nextVec b' wBar' l).ofLp r₀ * deriv (leakyReLU α) z_i * u_i.ofLp c₀))
        ((nextVec b' wBar' l).ofLp r₀ * deriv (leakyReLU α) z_i * u_i.ofLp c₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        ((nextVec b' wBar' l).ofLp r₀ * deriv (leakyReLU α) z_i * u_i.ofLp c₀)).const_add
        (gammaBar 1 a' b' wBar' l * leakyReLU α z_i)
    have hlin_d' : HasDerivAt
        (fun t : ℝ ↦
          ⟪nextVec b' wBar' l, ffHiddenAct (leakyReLU α) (W' + t • E) (X i) l.castSucc.succ⟫_ℝ)
        ((nextVec b' wBar' l).ofLp r₀ * deriv (leakyReLU α) z_i * u_i.ofLp c₀) 0 :=
      hlin_d.congr_of_eventuallyEq hinner_ev
    have houter : HasDerivAt ((leakyReLU α)^[m - l.1])
        (deriv ((leakyReLU α)^[m - l.1]) (gammaBar 1 a' b' wBar' l * leakyReLU α z_i))
        (gammaBar 1 a' b' wBar' l * leakyReLU α z_i) := by
      refine l.lastCases ?_ (fun j ↦ ?_)
      · simp only [Fin.val_last, Nat.sub_self, Function.iterate_zero]
        simpa using hasDerivAt_id _
      · have hw_ne : gammaBar 1 a' b' wBar' j.castSucc * leakyReLU α z_i ≠ 0 := by
          refine mul_ne_zero (hgam_pos j).ne' ?_
          rw [show leakyReLU α z_i = (leakyReLU α)^[1] z_i by rw [Function.iterate_one]]
          exact iterate_leakyReLU_ne_zero α 1 hz_ne fun ⟨hα0, hz_lt⟩ ↦ by
            have hpos_i : 0 < ⟪v, X i⟫_ℝ := by
              rcases lt_or_gt_of_ne (hv i hXi) with hlt | hgt
              · exact (hnot ⟨hα0, hlt⟩).elim
              · exact hgt
            have hz_pos : 0 < z_i := by
              dsimp only [z_i]; rw [hα0]
              exact mul_pos (hls_pos l) (by
                rw [iterate_leakyReLU_of_nonneg 0 l.1 hpos_i.le]
                exact mul_pos (posSlope_pos 0 l.1) hpos_i)
            linarith
        exact (hasDerivAt_iterate_leakyReLU_ne_zero α (m - j.castSucc.1) hw_ne).congr_deriv
          (hasDerivAt_iterate_leakyReLU_ne_zero α (m - j.castSucc.1) hw_ne).deriv.symm
    have hval0 : ⟪nextVec b' wBar' l,
          ffHiddenAct (leakyReLU α) (W' + (0 : ℝ) • E) (X i) l.castSucc.succ⟫_ℝ =
        gammaBar 1 a' b' wBar' l * leakyReLU α z_i := by
      have h0 := hinner_ev.self_of_nhds
      dsimp only at h0
      rw [zero_mul, add_zero] at h0
      exact h0
    have hcomp := (houter.comp_of_eq (0 : ℝ) hlin_d' hval0.symm).const_mul
      (upperScale 1 a' b' wBar' l)
    have hcomp' : HasDerivAt
        (fun t : ℝ ↦ ffNet (leakyReLU α) (W' + t • E) (X i))
        (upperScale 1 a' b' wBar' l *
          (deriv ((leakyReLU α)^[m - l.1]) (gammaBar 1 a' b' wBar' l * leakyReLU α z_i) *
            ((nextVec b' wBar' l).ofLp r₀ * deriv (leakyReLU α) z_i * u_i.ofLp c₀))) (0 : ℝ) :=
      hcomp.congr_of_eventuallyEq (.of_forall fun t ↦ hnet_eq t)
    refine hcomp'.congr_deriv ?_; dsimp only [z_i, u_i]; ring
  refine ⟨hdiff_W', fun r₀ c₀ ↦ ?_, fun j r₀ c₀ ↦ ?_, fun r₀ c₀ ↦ ?_⟩
  · let c₀' : Fin (dims 0) := c₀
    refine grad_mat_eq_of_hasDerivAt hdiff_W' (0 : Fin (m + 1)).castSucc r₀ c₀ ?_
    rw [show (fun t : ℝ ↦ ffNCF (leakyReLU α) X y
        (W' + t • singleEntry (0 : Fin (m + 1)).castSucc r₀ c₀)) = fun t ↦ ∑ i : Fin n, y.ofLp i *
        ffNet (leakyReLU α) (W' + t • singleEntry (0 : Fin (m + 1)).castSucc r₀ c₀) (X i) from
      funext fun t ↦ ffNCF_apply _ X y _]
    change HasDerivAt _ (upperScale 1 a' b' wBar' 0 * (nextVec b' wBar' 0).ofLp r₀ *
      (gradient (reducedNCF (leakyReLU α) (m + 1) X y) v).ofLp c₀') 0
    rw [(grad_reducedNCF_of_off_hyperplane α (m + 1) X y hv).2 c₀', Finset.mul_sum]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    by_cases hcase : X i = 0 ∨ (X i ≠ 0 ∧ α = 0 ∧ ⟪v, X i⟫_ℝ < 0)
    · have h0 : upperScale 1 a' b' wBar' 0 * (nextVec b' wBar' 0).ofLp r₀ *
          (y.ofLp i * deriv ((leakyReLU α)^[m + 1]) ⟪X i, v⟫_ℝ * (X i).ofLp c₀') = 0 := by
        rcases hcase with hXi | ⟨_, rfl, hlt⟩
        · simp [hXi]
        · have hv_lt : ⟪X i, v⟫_ℝ < 0 := by rwa [real_inner_comm]
          rw [(hasDerivAt_iterate_leakyReLU_ne_zero 0 (m + 1) hv_lt.ne).deriv,
            ite_eq_right (not_lt.2 hv_lt.le)]
          simp [negSlope]
      rw [h0]
      exact (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [(hnet_ev_zero i hcase).comp_tendsto
          (htend (singleEntry (0 : Fin (m + 1)).castSucc r₀ c₀))] with t ht
        change y.ofLp i *
          ffNet (leakyReLU α) (W' + t • singleEntry (0 : Fin (m + 1)).castSucc r₀ c₀) (X i) = 0
        have hzero :
            ffNet (leakyReLU α) (W' + t • singleEntry (0 : Fin (m + 1)).castSucc r₀ c₀) (X i) =
              0 := ht
        rw [hzero, mul_zero])
    · push Not at hcase
      have hXi := hcase.1
      have hnot : ¬(α = 0 ∧ ⟪v, X i⟫_ℝ < 0) := fun ⟨hα0, hlt⟩ ↦ not_le_of_gt hlt (hcase.2 hXi hα0)
      have hv_ne := hv i hXi
      refine ((hderiv_pert 0 r₀ c₀ i hXi hnot).const_mul (y.ofLp i)).congr_deriv ?_
      simp only [Fin.val_zero, Nat.sub_zero, lowerScale_zero, Function.iterate_zero, id_eq,
        one_mul]
      have hd_eq : deriv ((leakyReLU α)^[m]) (gammaBar 1 a' b' wBar' 0 * leakyReLU α ⟪v, X i⟫_ℝ) *
          deriv (leakyReLU α) ⟪v, X i⟫_ℝ = deriv ((leakyReLU α)^[m + 1]) ⟪X i, v⟫_ℝ := by
        rcases eq_or_ne m 0 with rfl | hm
        · simp [real_inner_comm (X i) v]
        · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
          let j0 : Fin m := ⟨0, hm_pos⟩
          have h0_eq : (0 : Fin (m + 1)) = j0.castSucc := Fin.ext rfl
          have hs1 : leakyReLU α ⟪v, X i⟫_ℝ ≠ 0 := by
            simpa using iterate_leakyReLU_ne_zero α 1 hv_ne hnot
          rw [h0_eq, deriv_iterate_leakyReLU_mul_pos α m (hgam_pos j0) hs1,
            deriv_iterate_leakyReLU_comp_one α m hv_ne hnot, real_inner_comm (X i) v]
      have hact0 :
          (ffHiddenAct (leakyReLU α) W' (X i) (0 : Fin (m + 1)).castSucc.castSucc).ofLp c₀ =
            (X i).ofLp c₀' := by
        have h1 : ffHiddenAct (leakyReLU α) W' (X i) (0 : Fin (m + 1)).castSucc.castSucc = X i :=
          ffHiddenAct_zero _ _ _
        change
          (ffHiddenAct (leakyReLU α) W' (X i) (0 : Fin (m + 1)).castSucc.castSucc).ofLp c₀' = _
        rw [h1]
      rw [hact0]
      change y.ofLp i * (upperScale 1 a' b' wBar' 0 *
        deriv ((leakyReLU α)^[m]) (gammaBar 1 a' b' wBar' 0 * leakyReLU α ⟪v, X i⟫_ℝ) *
        ((nextVec b' wBar' 0).ofLp r₀ * deriv (leakyReLU α) ⟪v, X i⟫_ℝ * (X i).ofLp c₀')) = _
      linear_combination y.ofLp i * upperScale 1 a' b' wBar' 0 * (nextVec b' wBar' 0).ofLp r₀ *
        (X i).ofLp c₀' * hd_eq
  · refine grad_mat_eq_of_hasDerivAt hdiff_W' j.succ.castSucc r₀ c₀ ?_
    rw [show (fun t : ℝ ↦ ffNCF (leakyReLU α) X y
        (W' + t • singleEntry j.succ.castSucc r₀ c₀)) = fun t ↦ ∑ i : Fin n, y.ofLp i *
        ffNet (leakyReLU α) (W' + t • singleEntry j.succ.castSucc r₀ c₀) (X i) from
      funext fun t ↦ ffNCF_apply _ X y _]
    change HasDerivAt _ (upperScale 1 a' b' wBar' j.succ * lowerScale 1 a' b' wBar' j.castSucc *
      (nextVec b' wBar' j.succ).ofLp r₀ * reducedNCF (leakyReLU α) (m + 1) X y v *
      (a' j.castSucc).ofLp c₀) 0
    rw [reducedNCF_apply, Finset.mul_sum, Finset.sum_mul]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    by_cases hcase : X i = 0 ∨ (X i ≠ 0 ∧ α = 0 ∧ ⟪v, X i⟫_ℝ < 0)
    · have h0 : upperScale 1 a' b' wBar' j.succ * lowerScale 1 a' b' wBar' j.castSucc *
          (nextVec b' wBar' j.succ).ofLp r₀ *
          (y.ofLp i * (leakyReLU α)^[m + 1] ⟪X i, v⟫_ℝ) * (a' j.castSucc).ofLp c₀ = 0 := by
        rcases hcase with hXi | ⟨_, rfl, hlt⟩
        · simp [hXi, iterate_leakyReLU_zero]
        · have hv_lt : ⟪X i, v⟫_ℝ < 0 := by rwa [real_inner_comm]
          rw [iterate_leakyReLU_of_nonpos 0 (m + 1) hv_lt.le]
          simp [negSlope]
      rw [h0]
      exact (hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [(hnet_ev_zero i hcase).comp_tendsto
          (htend (singleEntry j.succ.castSucc r₀ c₀))] with t ht
        change y.ofLp i *
          ffNet (leakyReLU α) (W' + t • singleEntry j.succ.castSucc r₀ c₀) (X i) = 0
        have hzero :
            ffNet (leakyReLU α) (W' + t • singleEntry j.succ.castSucc r₀ c₀) (X i) = 0 := ht
        rw [hzero, mul_zero])
    · push Not at hcase
      have hXi := hcase.1
      have hnot : ¬(α = 0 ∧ ⟪v, X i⟫_ℝ < 0) := fun ⟨hα0, hlt⟩ ↦ not_le_of_gt hlt (hcase.2 hXi hα0)
      have hv_ne := hv i hXi
      refine ((hderiv_pert j.succ r₀ c₀ i hXi hnot).const_mul (y.ofLp i)).congr_deriv ?_
      have hact_c : (ffHiddenAct (leakyReLU α) W' (X i) j.succ.castSucc.castSucc).ofLp c₀ =
          lowerScale 1 a' b' wBar' j.castSucc * (leakyReLU α)^[j.1 + 1] ⟪v, X i⟫_ℝ *
            (a' j.castSucc).ofLp c₀ := by
        change (ffHiddenAct (leakyReLU α) W' (X i) j.castSucc.castSucc.succ).ofLp c₀ = _
        rw [hact_rank (X i) j.castSucc, PiLp.smul_apply, smul_eq_mul]; rfl
      rw [hact_c]
      let s := ⟪v, X i⟫_ℝ
      have hs_j : (leakyReLU α)^[j.1 + 1] s ≠ 0 :=
        iterate_leakyReLU_ne_zero α (j.1 + 1) hv_ne hnot
      have hnot_j : ¬(α = 0 ∧ (leakyReLU α)^[j.1 + 1] s < 0) := fun ⟨hα0, hlt⟩ ↦ by
        have hpos_s : 0 < s := by
          rcases lt_or_gt_of_ne hv_ne with h1 | h2
          · exact (hnot ⟨hα0, h1⟩).elim
          · exact h2
        rw [hα0, iterate_leakyReLU_of_nonneg 0 (j.1 + 1) hpos_s.le] at hlt
        linarith [mul_pos (posSlope_pos 0 (j.1 + 1)) hpos_s]
      have hd1 : deriv (leakyReLU α)
            (lowerScale 1 a' b' wBar' j.succ * (leakyReLU α)^[(j.succ).1] s) =
          deriv (leakyReLU α) ((leakyReLU α)^[j.1 + 1] s) := by
        simpa [Fin.val_succ] using deriv_iterate_leakyReLU_mul_pos α 1 (hls_pos j.succ) hs_j
      have hd2 : deriv ((leakyReLU α)^[m - (j.succ).1])
            (gammaBar 1 a' b' wBar' j.succ *
              leakyReLU α (lowerScale 1 a' b' wBar' j.succ * (leakyReLU α)^[(j.succ).1] s)) *
          deriv (leakyReLU α) ((leakyReLU α)^[j.1 + 1] s) =
          deriv ((leakyReLU α)^[m - (j.succ).1 + 1]) ((leakyReLU α)^[j.1 + 1] s) := by
        have hls_in :
            leakyReLU α (lowerScale 1 a' b' wBar' j.succ * (leakyReLU α)^[(j.succ).1] s) =
            lowerScale 1 a' b' wBar' j.succ * leakyReLU α ((leakyReLU α)^[j.1 + 1] s) := by
          simpa [Fin.val_succ] using leakyReLU_smul_nonneg α (hls_pos j.succ).le _
        rw [hls_in, ← mul_assoc]
        refine j.succ.lastCases ?_ (fun k ↦ ?_)
        · simp
        · have hprod_pos :
              0 < gammaBar 1 a' b' wBar' k.castSucc * lowerScale 1 a' b' wBar' k.castSucc :=
            mul_pos (hgam_pos k) (hls_pos k.castSucc)
          have hs_j1 : leakyReLU α ((leakyReLU α)^[j.1 + 1] s) ≠ 0 := by
            simpa using iterate_leakyReLU_ne_zero α 1 hs_j hnot_j
          rw [deriv_iterate_leakyReLU_mul_pos α (m - k.castSucc.1) hprod_pos hs_j1]
          exact deriv_iterate_leakyReLU_comp_one α (m - k.castSucc.1) hs_j hnot_j
      have hd3 : deriv ((leakyReLU α)^[m - (j.succ).1 + 1]) ((leakyReLU α)^[j.1 + 1] s) *
          (leakyReLU α)^[j.1 + 1] s = (leakyReLU α)^[m + 1] s := by
        have hcomp : ∀ (q₁ q₂ : ℕ),
            deriv ((leakyReLU α)^[q₁]) ((leakyReLU α)^[q₂] s) * deriv ((leakyReLU α)^[q₂]) s =
              deriv ((leakyReLU α)^[q₁ + q₂]) s := by
          intro q₁; induction q₁ with
          | zero => intro q₂; simp
          | succ q₁ ih =>
              intro q₂
              have hnot_q₂ : ¬(α = 0 ∧ (leakyReLU α)^[q₂] s < 0) := by
                rcases q₂ with _ | q₂
                · simpa using hnot
                · intro ⟨hα0, hlt⟩
                  have hpos_s : 0 < s := by
                    rcases lt_or_gt_of_ne hv_ne with h1 | h2
                    · exact (hnot ⟨hα0, h1⟩).elim
                    · exact h2
                  rw [hα0, iterate_leakyReLU_of_nonneg 0 (q₂ + 1) hpos_s.le] at hlt
                  linarith [mul_pos (posSlope_pos 0 (q₂ + 1)) hpos_s]
              have hstep : deriv ((leakyReLU α)^[q₁ + 1]) ((leakyReLU α)^[q₂] s) =
                  deriv ((leakyReLU α)^[q₁]) ((leakyReLU α)^[q₂ + 1] s) *
                    deriv (leakyReLU α) ((leakyReLU α)^[q₂] s) := by
                have hinner : HasDerivAt (leakyReLU α)
                    (deriv (leakyReLU α) ((leakyReLU α)^[q₂] s)) ((leakyReLU α)^[q₂] s) :=
                  (hasDerivAt_iterate_leakyReLU_ne_zero α 1
                    (iterate_leakyReLU_ne_zero α q₂ hv_ne hnot)).congr_deriv
                    (hasDerivAt_iterate_leakyReLU_ne_zero α 1
                      (iterate_leakyReLU_ne_zero α q₂ hv_ne hnot)).deriv.symm
                have houter' : HasDerivAt ((leakyReLU α)^[q₁])
                    (deriv ((leakyReLU α)^[q₁]) ((leakyReLU α)^[q₂ + 1] s))
                    (leakyReLU α ((leakyReLU α)^[q₂] s)) := by
                  rw [← Function.iterate_succ_apply' (leakyReLU α) q₂ s]
                  have hne := iterate_leakyReLU_ne_zero α (q₂ + 1) hv_ne hnot
                  exact (hasDerivAt_iterate_leakyReLU_ne_zero α q₁ hne).congr_deriv
                    (hasDerivAt_iterate_leakyReLU_ne_zero α q₁ hne).deriv.symm
                have hc := houter'.comp ((leakyReLU α)^[q₂] s) hinner
                rw [show (leakyReLU α)^[q₁] ∘ leakyReLU α = (leakyReLU α)^[q₁ + 1] from
                  funext fun x ↦ (Function.iterate_succ_apply _ q₁ x).symm] at hc
                exact hc.deriv
              have h2 := deriv_iterate_leakyReLU_comp_one α q₂ hv_ne hnot
              have hih := ih (q₂ + 1)
              have h3 :
                  deriv (leakyReLU α) ((leakyReLU α)^[q₂] s) * deriv ((leakyReLU α)^[q₂]) s =
                  deriv ((leakyReLU α)^[q₂ + 1]) s := by
                have hinner2 : HasDerivAt ((leakyReLU α)^[q₂])
                    (deriv ((leakyReLU α)^[q₂]) s) s :=
                  (hasDerivAt_iterate_leakyReLU_ne_zero α q₂ hv_ne).congr_deriv
                    (hasDerivAt_iterate_leakyReLU_ne_zero α q₂ hv_ne).deriv.symm
                have houter2 : HasDerivAt (leakyReLU α)
                    (deriv (leakyReLU α) ((leakyReLU α)^[q₂] s)) ((leakyReLU α)^[q₂] s) :=
                  (hasDerivAt_iterate_leakyReLU_ne_zero α 1
                    (iterate_leakyReLU_ne_zero α q₂ hv_ne hnot)).congr_deriv
                    (hasDerivAt_iterate_leakyReLU_ne_zero α 1
                      (iterate_leakyReLU_ne_zero α q₂ hv_ne hnot)).deriv.symm
                have hc2 := houter2.comp s hinner2
                rw [show leakyReLU α ∘ (leakyReLU α)^[q₂] = (leakyReLU α)^[q₂ + 1] from
                  funext fun x ↦ (Function.iterate_succ_apply' _ q₂ x).symm] at hc2
                exact hc2.deriv.symm
              rw [hstep, mul_assoc, h3, hih, show q₁ + (q₂ + 1) = q₁ + 1 + q₂ by omega]
        calc deriv ((leakyReLU α)^[m - (j.succ).1 + 1]) ((leakyReLU α)^[j.1 + 1] s) *
              (leakyReLU α)^[j.1 + 1] s
            = deriv ((leakyReLU α)^[m - (j.succ).1 + 1]) ((leakyReLU α)^[j.1 + 1] s) *
                (deriv ((leakyReLU α)^[j.1 + 1]) s * s) := by
              rw [deriv_iterate_leakyReLU_mul_self α (j.1 + 1) hv_ne]
          _ = (deriv ((leakyReLU α)^[m - (j.succ).1 + 1]) ((leakyReLU α)^[j.1 + 1] s) *
                deriv ((leakyReLU α)^[j.1 + 1]) s) * s := by ring
          _ = deriv ((leakyReLU α)^[m - (j.succ).1 + 1 + (j.1 + 1)]) s * s := by
              rw [hcomp (m - (j.succ).1 + 1) (j.1 + 1)]
          _ = deriv ((leakyReLU α)^[m + 1]) s * s := by
              rw [show m - (j.succ).1 + 1 + (j.1 + 1) = m + 1 by
                simp only [Fin.val_succ]; have := j.2; omega]
          _ = (leakyReLU α)^[m + 1] s := deriv_iterate_leakyReLU_mul_self α (m + 1) hv_ne
      have hcomb : deriv ((leakyReLU α)^[m - (j.succ).1])
            (gammaBar 1 a' b' wBar' j.succ *
              leakyReLU α (lowerScale 1 a' b' wBar' j.succ * (leakyReLU α)^[(j.succ).1] s)) *
          deriv (leakyReLU α) (lowerScale 1 a' b' wBar' j.succ * (leakyReLU α)^[(j.succ).1] s) *
          (leakyReLU α)^[j.1 + 1] s = (leakyReLU α)^[m + 1] ⟪X i, v⟫_ℝ := by
        rw [hd1, hd2, hd3]; dsimp only [s]; rw [real_inner_comm (X i) v]
      dsimp only [s] at hcomb
      linear_combination y.ofLp i * upperScale 1 a' b' wBar' j.succ *
        lowerScale 1 a' b' wBar' j.castSucc * (nextVec b' wBar' j.succ).ofLp r₀ *
        (a' j.castSucc).ofLp c₀ * hcomb
  · refine grad_mat_eq_of_hasDerivAt hdiff_W' (Fin.last (m + 1)) r₀ c₀ ?_
    rw [show (fun t : ℝ ↦ ffNCF (leakyReLU α) X y
        (W' + t • singleEntry (Fin.last (m + 1)) r₀ c₀)) = fun t ↦ ∑ i : Fin n, y.ofLp i *
        ffNet (leakyReLU α) (W' + t • singleEntry (Fin.last (m + 1)) r₀ c₀) (X i) from
      funext fun t ↦ ffNCF_apply _ X y _]
    change HasDerivAt _ (lowerScale 1 a' b' wBar' (Fin.last m) *
      reducedNCF (leakyReLU α) (m + 1) X y v * (a' (Fin.last m)).ofLp c₀) 0
    rw [reducedNCF_apply, Finset.mul_sum, Finset.sum_mul]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hr0_val : r₀.1 = 0 := Nat.lt_one_iff.1 (lt_of_lt_of_eq r₀.2 hOut)
    have hact_c : (ffHiddenAct (leakyReLU α) W' (X i) (Fin.last (m + 1)).castSucc).ofLp c₀ =
        lowerScale 1 a' b' wBar' (Fin.last m) * (leakyReLU α)^[m + 1] ⟪X i, v⟫_ℝ *
          (a' (Fin.last m)).ofLp c₀ := by
      change (ffHiddenAct (leakyReLU α) W' (X i) (Fin.last m).castSucc.succ).ofLp c₀ = _
      rw [hact_rank (X i) (Fin.last m), PiLp.smul_apply, smul_eq_mul, real_inner_comm (X i) v]
      simp
    have hlin_t (t : ℝ) :
        ffNet (leakyReLU α) (W' + t • singleEntry (Fin.last (m + 1)) r₀ c₀) (X i) =
          ffNet (leakyReLU α) W' (X i) +
            t * (lowerScale 1 a' b' wBar' (Fin.last m) * (leakyReLU α)^[m + 1] ⟪X i, v⟫_ℝ *
              (a' (Fin.last m)).ofLp c₀) := by
      rw [ffNet_eq_dotProduct _ hOut, ffNet_eq_dotProduct _ hOut,
        ffHiddenAct_perturb_le (leakyReLU α) W' (Fin.last (m + 1)) r₀ c₀ t (X i)
          (Fin.last (m + 1)).castSucc (by simp)]
      have hrow (c) : (W' + t • singleEntry (Fin.last (m + 1)) r₀ c₀).mat
          (Fin.last (m + 1)) ⟨0, by simp [hOut]⟩ c =
          W'.mat (Fin.last (m + 1)) ⟨0, by simp [hOut]⟩ c + if c = c₀ then t else 0 := by
        rw [mat_add, mat_smul, Matrix.add_apply, Matrix.smul_apply, singleEntry_mat, smul_eq_mul]
        by_cases hc : c = c₀
        · simp [hr0_val, hc]
        · simp [hr0_val, hc, show c.1 ≠ c₀.1 from fun h ↦ hc (Fin.ext h)]
      simp_rw [hrow, add_mul, Finset.sum_add_distrib]
      have hsing : (∑ x, (if x = c₀ then t else 0) *
          (ffHiddenAct (leakyReLU α) W' (X i) (Fin.last (m + 1)).castSucc).ofLp x) =
          t * (ffHiddenAct (leakyReLU α) W' (X i) (Fin.last (m + 1)).castSucc).ofLp c₀ := by
        simp
      rw [hsing, hact_c]
    simp_rw [hlin_t]
    have hd1 : HasDerivAt (fun t : ℝ ↦ ffNet (leakyReLU α) W' (X i) +
        t * (lowerScale 1 a' b' wBar' (Fin.last m) * (leakyReLU α)^[m + 1] ⟪X i, v⟫_ℝ *
          (a' (Fin.last m)).ofLp c₀))
        (lowerScale 1 a' b' wBar' (Fin.last m) * (leakyReLU α)^[m + 1] ⟪X i, v⟫_ℝ *
          (a' (Fin.last m)).ofLp c₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        (lowerScale 1 a' b' wBar' (Fin.last m) * (leakyReLU α)^[m + 1] ⟪X i, v⟫_ℝ *
          (a' (Fin.last m)).ofLp c₀)).const_add (ffNet (leakyReLU α) W' (X i))
    refine (hd1.const_mul (y.ofLp i)).congr_deriv ?_; ring

end Papers.arxiv_2403_08121
