module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, Aditi Sethia, "Envy-Free
   and Efficient Allocations for Graphical Valuations", arXiv:2410.14272,
   https://arxiv.org/abs/2410.14272. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shallow-Cut Ellipsoid Geometry for Fixed-Dimension Integer Programming

This module establishes the exact and finite-precision-perturbed shallow-cut ellipsoid geometry
(with shallow-cut depth parameter `α = -1 / (4 * p)` in dimension `p ≥ 2`) used to formalize
Lenstra's fixed-dimension integer programming theorem (**Theorem 7 (`thm:lenstra`,
`main.tex:286-289`)**) in `Papers.arxiv_2410_14272.LenstraFPT`.

## Main definitions

* `Papers.arxiv_2410_14272.shallowCutDir`, `shallowCutCenter`, `shallowCutShape`:
  the exact `α = -1 / (4 * p)` shallow-cut ellipsoid update for `p ≥ 2`.

## Main results

* `Papers.arxiv_2410_14272.posDef_inv_le_inv`, `posDef_det_le_det`:
  Loewner monotonicity of matrix inverse and determinant on positive definite real matrices.
* `Papers.arxiv_2410_14272.posDef_quadForm_ge_of_ball_subset`:
  an ellipsoid containing a Euclidean ball of radius `r` satisfies `r² ‖u‖² ≤ uᵀ Q u`.
* `Papers.arxiv_2410_14272.ellipsoid_inter_shallowHalfspace_subset`:
  exact containment `E(Q, c) ∩ {x | a · (x - c) ≤ (1 / (4 p)) √(aᵀ Q a)} ⊆ E(Q', c')`.
* `Papers.arxiv_2410_14272.det_shallowCutShape` and `det_perturbed_shallowCut_le`:
  exact determinant formula and perturbed volume contraction `det Q_new ≤ exp(-1 / (16 p)) det Q`.
* `Papers.arxiv_2410_14272.ellipsoid_perturbed_subset`:
  containment of `E(Q_ex, c_ex)` inside an inflated, rounded ellipsoid `E(Q_new, c_new)`.
-/

public section

namespace Papers.arxiv_2410_14272

open Matrix MeasureTheory

section PosDefHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric quadratic-form inequality `uᵀ A u ≤ uᵀ B u` implies `zᵀ B⁻¹ z ≤ zᵀ A⁻¹ z`
for positive definite real matrices `A, B`. -/
theorem posDef_inv_le_inv {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : ∀ u : ι → ℝ, u ⬝ᵥ (A *ᵥ u) ≤ u ⬝ᵥ (B *ᵥ u)) (z : ι → ℝ) :
    z ⬝ᵥ (B⁻¹ *ᵥ z) ≤ z ⬝ᵥ (A⁻¹ *ᵥ z) := by
  set y : ι → ℝ := B⁻¹ *ᵥ z
  have hBy : B *ᵥ y = z := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det B).mp hB.isUnit), one_mulVec]
  have hAinv_z : A *ᵥ (A⁻¹ *ᵥ z) = z := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit), one_mulVec]
  have hcs : (y ⬝ᵥ z) ^ 2 ≤ (y ⬝ᵥ (A *ᵥ y)) * (z ⬝ᵥ (A⁻¹ *ᵥ z)) := by
    have h := hA.star_dotProduct_mulVec_mul_le y (A⁻¹ *ᵥ z)
    simp only [star_trivial] at h
    rw [hAinv_z] at h
    have hsym : (A⁻¹ *ᵥ z) ⬝ᵥ z = z ⬝ᵥ (A⁻¹ *ᵥ z) := dotProduct_comm _ _
    rw [hsym] at h
    simpa [sq] using h
  have hyz : y ⬝ᵥ z = z ⬝ᵥ (B⁻¹ *ᵥ z) := dotProduct_comm _ _
  have hyBy : y ⬝ᵥ (B *ᵥ y) = z ⬝ᵥ (B⁻¹ *ᵥ z) := by rw [hBy, hyz]
  have hnonneg : 0 ≤ z ⬝ᵥ (B⁻¹ *ᵥ z) := by
    simpa using hB.inv.posSemidef.dotProduct_mulVec_nonneg z
  have hAinv_nn : 0 ≤ z ⬝ᵥ (A⁻¹ *ᵥ z) := by
    simpa using hA.inv.posSemidef.dotProduct_mulVec_nonneg z
  have hsq : (z ⬝ᵥ (B⁻¹ *ᵥ z)) ^ 2 ≤ (z ⬝ᵥ (B⁻¹ *ᵥ z)) * (z ⬝ᵥ (A⁻¹ *ᵥ z)) := by
    rw [hyz] at hcs
    calc (z ⬝ᵥ (B⁻¹ *ᵥ z)) ^ 2 ≤ (y ⬝ᵥ (A *ᵥ y)) * (z ⬝ᵥ (A⁻¹ *ᵥ z)) := hcs
      _ ≤ (y ⬝ᵥ (B *ᵥ y)) * (z ⬝ᵥ (A⁻¹ *ᵥ z)) :=
          mul_le_mul_of_nonneg_right (hAB y) hAinv_nn
      _ = (z ⬝ᵥ (B⁻¹ *ᵥ z)) * (z ⬝ᵥ (A⁻¹ *ᵥ z)) := by rw [hyBy]
  rcases hnonneg.eq_or_lt with h0 | hpos
  · rw [← h0]; exact hAinv_nn
  · nlinarith

/-- Loewner monotonicity of determinant on positive definite real matrices. -/
theorem posDef_det_le_det {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : ∀ u : ι → ℝ, u ⬝ᵥ (A *ᵥ u) ≤ u ⬝ᵥ (B *ᵥ u)) :
    A.det ≤ B.det := by
  have hsub : ellipsoid A 0 ⊆ ellipsoid B 0 := fun x hx => by
    rw [mem_ellipsoid, sub_zero] at hx ⊢
    exact (posDef_inv_le_inv hA hB hAB x).trans hx
  have hvol := measure_mono (μ := volume) hsub
  rw [volume_ellipsoid hA, volume_ellipsoid hB] at hvol
  have hsq := (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp <|
    (ENNReal.mul_le_mul_iff_left volume_ellipsoid_one_zero_pos.ne'
      volume_ellipsoid_one_zero_lt_top.ne).mp hvol
  have h := mul_self_le_mul_self (Real.sqrt_nonneg _) hsq
  rwa [Real.mul_self_sqrt hA.det_pos.le, Real.mul_self_sqrt hB.det_pos.le] at h

omit [Fintype ι] [DecidableEq ι] in
/-- Diagonal entries of a positive definite matrix are positive and bounded by its trace. -/
theorem posDef_diag_pos [Finite ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) (i : ι) : 0 < A i i := by
  classical
  have := Fintype.ofFinite ι
  have hne : (Pi.single i (1 : ℝ) : ι → ℝ) ≠ 0 := by
    intro h
    have := congrFun h i
    simp at this
  have h := hA.dotProduct_mulVec_pos hne
  simpa [dotProduct, mulVec, Pi.single_apply] using h

omit [Fintype ι] [DecidableEq ι] in
/-- Every off-diagonal entry of a positive definite matrix satisfies `(A i j)² ≤ A i i * A j j`. -/
theorem posDef_entry_sq_le [Finite ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) (i j : ι) :
    (A i j) ^ 2 ≤ A i i * A j j := by
  classical
  have := Fintype.ofFinite ι
  have h := hA.star_dotProduct_mulVec_mul_le (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  simpa [star_trivial, dotProduct, mulVec, Pi.single_apply, sq] using h

omit [DecidableEq ι] in
/-- Every entry of a positive definite matrix has absolute value at most its trace. -/
theorem posDef_entry_abs_le_trace {A : Matrix ι ι ℝ} (hA : A.PosDef) (i j : ι) :
    |A i j| ≤ A.trace := by
  have hdiag : ∀ k : ι, A k k ≤ A.trace := fun k => by
    rw [Matrix.trace]
    exact Finset.single_le_sum (fun l _ => (posDef_diag_pos hA l).le) (Finset.mem_univ k)
  have htr : 0 ≤ A.trace := (posDef_diag_pos hA i).le.trans (hdiag i)
  have hsq : (A i j) ^ 2 ≤ A.trace ^ 2 := by
    calc (A i j) ^ 2 ≤ A i i * A j j := posDef_entry_sq_le hA i j
      _ ≤ A.trace * A.trace :=
          mul_le_mul (hdiag i) (hdiag j) (posDef_diag_pos hA j).le htr
      _ = A.trace ^ 2 := (sq _).symm
  exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg htr)

omit [DecidableEq ι] in
/-- Every positive definite matrix satisfies `uᵀ A u ≤ (trace A) · (u · u)`. -/
theorem posDef_quadForm_le_trace {A : Matrix ι ι ℝ} (hA : A.PosDef) (u : ι → ℝ) :
    u ⬝ᵥ (A *ᵥ u) ≤ A.trace * (u ⬝ᵥ u) := by
  have h1 : u ⬝ᵥ (A *ᵥ u) ≤ (∑ i : ι, |u i| * Real.sqrt (A i i)) ^ 2 := by
    calc u ⬝ᵥ (A *ᵥ u) = ∑ i : ι, ∑ j : ι, u i * A i j * u j := by
          simp [dotProduct, mulVec, Finset.mul_sum, mul_left_comm, mul_comm]
      _ ≤ ∑ i : ι, ∑ j : ι, |u i| * Real.sqrt (A i i) * (|u j| * Real.sqrt (A j j)) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have hsq : |A i j| ≤ Real.sqrt (A i i) * Real.sqrt (A j j) := by
            have h := posDef_entry_sq_le hA i j
            have hi := (posDef_diag_pos hA i).le
            have hj := (posDef_diag_pos hA j).le
            rw [← Real.sqrt_mul hi]
            exact Real.le_sqrt_of_sq_le (by simpa [sq_abs] using h)
          calc u i * A i j * u j ≤ |u i * A i j * u j| := le_abs_self _
            _ = |u i| * |A i j| * |u j| := by rw [abs_mul, abs_mul]
            _ ≤ |u i| * (Real.sqrt (A i i) * Real.sqrt (A j j)) * |u j| := by gcongr
            _ = |u i| * Real.sqrt (A i i) * (|u j| * Real.sqrt (A j j)) := by ring
      _ = (∑ i : ι, |u i| * Real.sqrt (A i i)) ^ 2 := by
          rw [sq, Finset.sum_mul_sum]
  have hcs : (∑ i : ι, |u i| * Real.sqrt (A i i)) ^ 2 ≤
      (∑ i : ι, |u i| ^ 2) * (∑ i : ι, (Real.sqrt (A i i)) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |u i|) (fun i => Real.sqrt (A i i))
  have hu : ∑ i : ι, |u i| ^ 2 = u ⬝ᵥ u := by
    simp [dotProduct, sq]
  have htr : ∑ i : ι, (Real.sqrt (A i i)) ^ 2 = A.trace := by
    rw [Matrix.trace]
    exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (posDef_diag_pos hA i).le
  rw [hu, htr] at hcs
  linarith

omit [DecidableEq ι] in
/-- Symmetric error bound: if `|E i j| ≤ η` for all `i, j`, then
`|uᵀ E u| ≤ card ι * η * (u · u)`. -/
theorem abs_quadForm_le_card_mul {E : Matrix ι ι ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hE : ∀ i j, |E i j| ≤ η) (u : ι → ℝ) :
    |u ⬝ᵥ (E *ᵥ u)| ≤ (Fintype.card ι : ℝ) * η * (u ⬝ᵥ u) := by
  have h1 : |u ⬝ᵥ (E *ᵥ u)| ≤ η * (∑ i : ι, |u i|) ^ 2 := by
    calc |u ⬝ᵥ (E *ᵥ u)| = |∑ i : ι, ∑ j : ι, u i * E i j * u j| := by
          congr 1
          simp [dotProduct, mulVec, Finset.mul_sum, mul_left_comm, mul_comm]
      _ ≤ ∑ i : ι, |∑ j : ι, u i * E i j * u j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, |u i * E i j * u j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, η * (|u i| * |u j|) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have := mul_le_mul_of_nonneg_left (hE i j) (abs_nonneg (u i))
          have := mul_le_mul_of_nonneg_right this (abs_nonneg (u j))
          linarith
      _ = η * (∑ i : ι, |u i|) ^ 2 := by
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
  have hcs : (∑ i : ι, |u i|) ^ 2 ≤ (Fintype.card ι : ℝ) * (u ⬝ᵥ u) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ => (1 : ℝ))
      (fun i => |u i|)
    simpa [dotProduct, sq_abs, sq] using h
  calc |u ⬝ᵥ (E *ᵥ u)| ≤ η * (∑ i : ι, |u i|) ^ 2 := h1
    _ ≤ η * ((Fintype.card ι : ℝ) * (u ⬝ᵥ u)) := mul_le_mul_of_nonneg_left hcs hη
    _ = (Fintype.card ι : ℝ) * η * (u ⬝ᵥ u) := by ring

/-- Support function of an ellipsoid: for `x ∈ E(Q, c)`, `a · (x - c) ≤ √(aᵀ Q a)`. -/
theorem dotProduct_sub_le_sqrt_of_mem_ellipsoid {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    {c x : ι → ℝ} (hx : x ∈ ellipsoid Q c) (a : ι → ℝ) :
    a ⬝ᵥ (x - c) ≤ Real.sqrt (a ⬝ᵥ (Q *ᵥ a)) := by
  rw [mem_ellipsoid] at hx
  have hQa : Q *ᵥ (Q⁻¹ *ᵥ (x - c)) = x - c := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det Q).mp hQ.isUnit), one_mulVec]
  have hcs := hQ.star_dotProduct_mulVec_mul_le a (Q⁻¹ *ᵥ (x - c))
  simp only [star_trivial] at hcs
  rw [hQa] at hcs
  have hsym : (Q⁻¹ *ᵥ (x - c)) ⬝ᵥ (x - c) = (x - c) ⬝ᵥ (Q⁻¹ *ᵥ (x - c)) := dotProduct_comm _ _
  rw [hsym] at hcs
  have haQ_nn : 0 ≤ a ⬝ᵥ (Q *ᵥ a) := by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg a
  have hsq : (a ⬝ᵥ (x - c)) ^ 2 ≤ a ⬝ᵥ (Q *ᵥ a) := by
    calc (a ⬝ᵥ (x - c)) ^ 2 = (a ⬝ᵥ (x - c)) * (a ⬝ᵥ (x - c)) := sq _
      _ ≤ (a ⬝ᵥ (Q *ᵥ a)) * ((x - c) ⬝ᵥ (Q⁻¹ *ᵥ (x - c))) := hcs
      _ ≤ (a ⬝ᵥ (Q *ᵥ a)) * 1 := mul_le_mul_of_nonneg_left hx haQ_nn
      _ = a ⬝ᵥ (Q *ᵥ a) := mul_one _
  exact (le_abs_self _).trans (Real.le_sqrt_of_sq_le (by simpa [sq_abs] using hsq))

/-- If the closed Euclidean ball of radius `r > 0` around `y₀` lies inside `E(Q, c)`, then
`r² · (u · u) ≤ uᵀ Q u` for every `u`, and consequently `r ^ (2 * card ι) ≤ Q.det`. -/
theorem posDef_quadForm_ge_of_ball_subset {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    {r : ℝ} (hr : 0 < r) {y₀ c : ι → ℝ}
    (hball : {x : ι → ℝ | (x - y₀) ⬝ᵥ (x - y₀) ≤ r ^ 2} ⊆ ellipsoid Q c) (u : ι → ℝ) :
    r ^ 2 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Q *ᵥ u) := by
  by_cases hu : u = 0
  · subst hu; simp
  have hu2 : 0 < u ⬝ᵥ u := by
    have hnn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    rcases hnn.eq_or_lt with h0 | hpos
    · exfalso
      apply hu; funext i
      have hsum : ∑ j : ι, u j * u j = 0 := h0.symm
      have hi : u i * u i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (u j))).mp hsum i
          (Finset.mem_univ i)
      exact mul_self_eq_zero.mp hi
    · exact hpos
  set nu := Real.sqrt (u ⬝ᵥ u)
  have hnu : 0 < nu := Real.sqrt_pos.mpr hu2
  set xp : ι → ℝ := y₀ + (r / nu) • u
  set xm : ι → ℝ := y₀ - (r / nu) • u
  have hxp : xp ∈ ellipsoid Q c := by
    apply hball
    change (xp - y₀) ⬝ᵥ (xp - y₀) ≤ r ^ 2
    have hsub : xp - y₀ = (r / nu) • u := by simp [xp]
    rw [hsub, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hnu2 : nu ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hu2.le
    rw [← hnu2]; field_simp; ring_nf; exact le_rfl
  have hxm : xm ∈ ellipsoid Q c := by
    apply hball
    change (xm - y₀) ⬝ᵥ (xm - y₀) ≤ r ^ 2
    have hsub : xm - y₀ = (-(r / nu)) • u := by simp [xm, neg_smul, sub_eq_add_neg]
    rw [hsub, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hnu2 : nu ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hu2.le
    rw [← hnu2]; field_simp; ring_nf; exact le_rfl
  have h1 := dotProduct_sub_le_sqrt_of_mem_ellipsoid hQ hxp u
  have h2 := dotProduct_sub_le_sqrt_of_mem_ellipsoid hQ hxm (-u)
  have hneg : (-u) ⬝ᵥ (Q *ᵥ (-u)) = u ⬝ᵥ (Q *ᵥ u) := by
    simp [mulVec_neg, dotProduct_neg, neg_dotProduct]
  rw [hneg] at h2
  have hadd : u ⬝ᵥ (xp - c) + (-u) ⬝ᵥ (xm - c) = 2 * r * nu := by
    have : u ⬝ᵥ (xp - c) + (-u) ⬝ᵥ (xm - c) = u ⬝ᵥ (xp - xm) := by
      simp [neg_dotProduct, dotProduct_sub]; ring
    rw [this]
    have hxpm : xp - xm = (2 * (r / nu)) • u := by
      funext i; simp [xp, xm]; ring
    rw [hxpm, dotProduct_smul, smul_eq_mul]
    have hnu2 : nu ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hu2.le
    rw [← hnu2]; field_simp
  have hle : r * nu ≤ Real.sqrt (u ⬝ᵥ (Q *ᵥ u)) := by linarith
  have hsq := mul_self_le_mul_self (by positivity) hle
  have huQ_nn : 0 ≤ u ⬝ᵥ (Q *ᵥ u) := by simpa using hQ.posSemidef.dotProduct_mulVec_nonneg u
  rw [Real.mul_self_sqrt huQ_nn] at hsq
  calc r ^ 2 * (u ⬝ᵥ u) = r ^ 2 * nu ^ 2 := by rw [Real.sq_sqrt hu2.le]
    _ = r * nu * (r * nu) := by ring
    _ ≤ u ⬝ᵥ (Q *ᵥ u) := hsq

/-- Corollary: if `B(y₀, r) ⊆ E(Q, c)`, then `r ^ (2 * card ι) ≤ Q.det`. -/
theorem pow_le_det_of_ball_subset {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    {r : ℝ} (hr : 0 < r) {y₀ c : ι → ℝ}
    (hball : {x : ι → ℝ | (x - y₀) ⬝ᵥ (x - y₀) ≤ r ^ 2} ⊆ ellipsoid Q c) :
    r ^ (2 * Fintype.card ι) ≤ Q.det := by
  have hle := posDef_det_le_det (PosDef.sq_smul_one hr.ne') hQ fun u => by
    simpa [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using
      posDef_quadForm_ge_of_ball_subset hQ hr hball u
  rwa [det_smul, det_one, mul_one, ← pow_mul] at hle

end PosDefHelpers

section ShallowCut

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Direction `d = Q a / √(aᵀ Q a)` of a shallow cut with normal `a`. -/
@[expose] noncomputable def shallowCutDir (Q : Matrix ι ι ℝ) (a : ι → ℝ) : ι → ℝ :=
  (Real.sqrt (a ⬝ᵥ (Q *ᵥ a)))⁻¹ • (Q *ᵥ a)

/-- Updated center `c' = c - (3 / (4 (n + 1))) · d` for the `α = -1 / (4 n)` shallow cut. -/
@[expose] noncomputable def shallowCutCenter (Q : Matrix ι ι ℝ) (c a : ι → ℝ) : ι → ℝ :=
  c - (3 / (4 * ((Fintype.card ι : ℝ) + 1))) • shallowCutDir Q a

/-- Updated shape `Q' = τ · (Q - σ · d dᵀ)` for the `α = -1 / (4 n)` shallow cut (`n ≥ 2`),
where `τ = (16 n² - 1) / (16 (n² - 1))` and `σ = 6 n / ((n + 1) (4 n - 1))`. -/
@[expose] noncomputable def shallowCutShape (Q : Matrix ι ι ℝ) (a : ι → ℝ) : Matrix ι ι ℝ :=
  let n : ℝ := (Fintype.card ι : ℝ)
  let τ : ℝ := (16 * n ^ 2 - 1) / (16 * (n ^ 2 - 1))
  let σ : ℝ := 6 * n / ((n + 1) * (4 * n - 1))
  τ • (Q - σ • vecMulVec (shallowCutDir Q a) (shallowCutDir Q a))

omit [DecidableEq ι] in
theorem shallowCutDir_eq (Q : Matrix ι ι ℝ) (a : ι → ℝ) :
    shallowCutDir Q a = (Real.sqrt (a ⬝ᵥ (Q *ᵥ a)))⁻¹ • (Q *ᵥ a) := rfl

omit [DecidableEq ι] in
theorem shallowCutCenter_eq (Q : Matrix ι ι ℝ) (c a : ι → ℝ) :
    shallowCutCenter Q c a = c - (3 / (4 * ((Fintype.card ι : ℝ) + 1))) • shallowCutDir Q a := rfl

omit [DecidableEq ι] in
theorem shallowCutShape_eq (Q : Matrix ι ι ℝ) (a : ι → ℝ) :
    shallowCutShape Q a =
      let n : ℝ := (Fintype.card ι : ℝ)
      let τ : ℝ := (16 * n ^ 2 - 1) / (16 * (n ^ 2 - 1))
      let σ : ℝ := 6 * n / ((n + 1) * (4 * n - 1))
      τ • (Q - σ • vecMulVec (shallowCutDir Q a) (shallowCutDir Q a)) := rfl

private noncomputable def shallowCutDual (Q : Matrix ι ι ℝ) (a : ι → ℝ) : ι → ℝ :=
  (Real.sqrt (a ⬝ᵥ (Q *ᵥ a)))⁻¹ • a

private noncomputable def shallowCutInv (Q : Matrix ι ι ℝ) (a : ι → ℝ) : Matrix ι ι ℝ :=
  let n : ℝ := (Fintype.card ι : ℝ)
  let τinv : ℝ := (16 * (n ^ 2 - 1)) / (16 * n ^ 2 - 1)
  let γ : ℝ := 6 * n / ((n - 1) * (4 * n + 1))
  τinv • (Q⁻¹ + γ • vecMulVec (shallowCutDual Q a) (shallowCutDual Q a))

omit [DecidableEq ι] in
private lemma mulVec_shallowCutDual (Q : Matrix ι ι ℝ) (a : ι → ℝ) :
    Q *ᵥ shallowCutDual Q a = shallowCutDir Q a := by
  simp [shallowCutDual, shallowCutDir, mulVec_smul]

private lemma inv_mulVec_shallowCutDir {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (a : ι → ℝ) :
    Q⁻¹ *ᵥ shallowCutDir Q a = shallowCutDual Q a := by
  rw [← mulVec_shallowCutDual, mulVec_mulVec,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det Q).mp hQ.isUnit), one_mulVec]

omit [DecidableEq ι] in
private lemma shallowCutDir_dotProduct_dual {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    {a : ι → ℝ} (ha : a ≠ 0) :
    shallowCutDir Q a ⬝ᵥ shallowCutDual Q a = 1 := by
  have hs : 0 < a ⬝ᵥ (Q *ᵥ a) := by simpa using hQ.dotProduct_mulVec_pos ha
  simp only [shallowCutDual, shallowCutDir, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm (Q *ᵥ a) a, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hs.le,
    inv_mul_cancel₀ hs.ne']

private lemma shallowCutShape_mul_inv {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    {a : ι → ℝ} (ha : a ≠ 0) (hn : 2 ≤ Fintype.card ι) :
    shallowCutShape Q a * shallowCutInv Q a = 1 := by
  have hn2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
  set n : ℝ := (Fintype.card ι : ℝ)
  have h1 : n - 1 ≠ 0 := by linarith
  have h2 : n + 1 ≠ 0 := by linarith
  have h3 : n ^ 2 - 1 ≠ 0 := by nlinarith
  have h4 : 16 * n ^ 2 - 1 ≠ 0 := by nlinarith
  have h5 : 4 * n - 1 ≠ 0 := by linarith
  have h6 : 4 * n + 1 ≠ 0 := by linarith
  set τ : ℝ := (16 * n ^ 2 - 1) / (16 * (n ^ 2 - 1))
  set τinv : ℝ := (16 * (n ^ 2 - 1)) / (16 * n ^ 2 - 1)
  set σ : ℝ := 6 * n / ((n + 1) * (4 * n - 1))
  set γ : ℝ := 6 * n / ((n - 1) * (4 * n + 1))
  have hda := shallowCutDir_dotProduct_dual hQ ha
  have hQQ : Q * Q⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det Q).mp hQ.isUnit)
  have hDQ : vecMulVec (shallowCutDir Q a) (shallowCutDir Q a) * Q⁻¹ =
      vecMulVec (shallowCutDir Q a) (shallowCutDual Q a) := by
    rw [vecMulVec_mul, ← mulVec_transpose, hQ.inv.isHermitian.isSymm.eq,
      inv_mulVec_shallowCutDir hQ]
  have hQW : Q * vecMulVec (shallowCutDual Q a) (shallowCutDual Q a) =
      vecMulVec (shallowCutDir Q a) (shallowCutDual Q a) := by
    rw [mul_vecMulVec, mulVec_shallowCutDual]
  have hDW : vecMulVec (shallowCutDir Q a) (shallowCutDir Q a) *
      vecMulVec (shallowCutDual Q a) (shallowCutDual Q a) =
      vecMulVec (shallowCutDir Q a) (shallowCutDual Q a) := by
    rw [vecMulVec_mul_vecMulVec, hda, one_smul]
  have hτ : τ * τinv = 1 := by
    dsimp only [τ, τinv]
    have hden : (16 * (n ^ 2 - 1)) * (16 * n ^ 2 - 1) ≠ 0 := by positivity
    rw [div_mul_div_comm, div_eq_one_iff_eq hden]
    ring
  have hd1 : (n - 1) * (4 * n + 1) ≠ 0 := mul_ne_zero h1 h6
  have hd2 : (n + 1) * (4 * n - 1) ≠ 0 := mul_ne_zero h2 h5
  have hγ : γ - σ - σ * γ = 0 := by
    dsimp only [γ, σ]
    have hmul : (6 * n / ((n - 1) * (4 * n + 1)) - 6 * n / ((n + 1) * (4 * n - 1)) -
        6 * n / ((n + 1) * (4 * n - 1)) * (6 * n / ((n - 1) * (4 * n + 1)))) *
        (((n - 1) * (4 * n + 1)) * ((n + 1) * (4 * n - 1))) = 0 := by
      have hsub1 : 6 * n / ((n - 1) * (4 * n + 1)) *
          (((n - 1) * (4 * n + 1)) * ((n + 1) * (4 * n - 1))) =
          6 * n * ((n + 1) * (4 * n - 1)) := by
        rw [← mul_assoc, div_mul_cancel₀ _ hd1]
      have hsub2 : 6 * n / ((n + 1) * (4 * n - 1)) *
          (((n - 1) * (4 * n + 1)) * ((n + 1) * (4 * n - 1))) =
          6 * n * ((n - 1) * (4 * n + 1)) := by
        rw [mul_comm ((n - 1) * (4 * n + 1)), ← mul_assoc, div_mul_cancel₀ _ hd2]
      have hsub3 : 6 * n / ((n + 1) * (4 * n - 1)) * (6 * n / ((n - 1) * (4 * n + 1))) *
          (((n - 1) * (4 * n + 1)) * ((n + 1) * (4 * n - 1))) = (6 * n) * (6 * n) := by
        rw [div_mul_div_comm, mul_comm ((n - 1) * (4 * n + 1)),
          div_mul_cancel₀ _ (mul_ne_zero hd2 hd1)]
      rw [sub_mul, sub_mul, hsub1, hsub2, hsub3]; ring
    exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hd1 hd2)
  change (τ • (Q - σ • vecMulVec (shallowCutDir Q a) (shallowCutDir Q a))) *
    (τinv • (Q⁻¹ + γ • vecMulVec (shallowCutDual Q a) (shallowCutDual Q a))) = 1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hτ, one_smul,
    Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hQQ, Matrix.mul_smul, hQW,
    Matrix.smul_mul, hDQ, Matrix.smul_mul, Matrix.mul_smul, hDW, smul_smul]
  set M := vecMulVec (shallowCutDir Q a) (shallowCutDual Q a)
  calc (1 + γ • M) - (σ • M + (σ * γ) • M) = 1 + (γ - σ - σ * γ) • M := by module
    _ = 1 := by rw [hγ, zero_smul, add_zero]

omit [DecidableEq ι] in
/-- The shallow-cut updated shape matrix is positive definite for `n ≥ 2`. -/
theorem posDef_shallowCutShape {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    {a : ι → ℝ} (ha : a ≠ 0) (hn : 2 ≤ Fintype.card ι) :
    (shallowCutShape Q a).PosDef := by
  classical
  have hn2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
  set n : ℝ := (Fintype.card ι : ℝ)
  have hτpos : 0 < (16 * (n ^ 2 - 1)) / (16 * n ^ 2 - 1) := by
    apply div_pos <;> nlinarith
  have hγpos : 0 ≤ 6 * n / ((n - 1) * (4 * n + 1)) := by
    apply div_nonneg <;> nlinarith
  have hinv_psd : (shallowCutInv Q a).PosSemidef := by
    refine PosSemidef.smul (PosSemidef.add hQ.inv.posSemidef (PosSemidef.smul ?_ hγpos)) hτpos.le
    simpa using posSemidef_vecMulVec_self_star (shallowCutDual Q a)
  have hmul := shallowCutShape_mul_inv hQ ha hn
  have hunit : IsUnit (shallowCutInv Q a) :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_det_of_left_inverse hmul)
  have := (hinv_psd.posDef_iff_isUnit.mpr hunit).inv
  rwa [inv_eq_left_inv hmul] at this

/-- **Exact shallow-cut containment** (`α = -1 / (4 n)`, `n ≥ 2`):
`E(Q, c) ∩ {x | a · (x - c) ≤ (1 / (4 n)) √(aᵀ Q a)} ⊆ E(Q', c')`. -/
theorem ellipsoid_inter_shallowHalfspace_subset {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    {a : ι → ℝ} (ha : a ≠ 0) (hn : 2 ≤ Fintype.card ι) (c : ι → ℝ) :
    ellipsoid Q c ∩ {x | a ⬝ᵥ (x - c) ≤ (1 / (4 * (Fintype.card ι : ℝ))) *
        Real.sqrt (a ⬝ᵥ (Q *ᵥ a))} ⊆
      ellipsoid (shallowCutShape Q a) (shallowCutCenter Q c a) := by
  rintro x ⟨hxE, hxH⟩
  rw [Set.mem_ofPred_eq] at hxH
  rw [mem_ellipsoid] at hxE ⊢
  rw [inv_eq_right_inv (shallowCutShape_mul_inv hQ ha hn)]
  have hn2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  set y := x - c with hy
  set d := shallowCutDir Q a with hd
  set a' := shallowCutDual Q a with ha'
  have hz : x - shallowCutCenter Q c a = y + (3 / (4 * (n + 1))) • d := by
    simp only [shallowCutCenter, hy, hd, ← hn_def]; abel
  rw [hz]
  have hda : d ⬝ᵥ a' = 1 := shallowCutDir_dotProduct_dual hQ ha
  have had : a' ⬝ᵥ d = 1 := by rw [dotProduct_comm]; exact hda
  have hQd : Q⁻¹ *ᵥ d = a' := inv_mulVec_shallowCutDir hQ a
  have hW (v : ι → ℝ) : vecMulVec a' a' *ᵥ v = (a' ⬝ᵥ v) • a' := by
    rw [vecMulVec_mulVec, op_smul_eq_smul]
  set q := y ⬝ᵥ (Q⁻¹ *ᵥ y) with hq
  set t := a' ⬝ᵥ y with ht
  have hya : y ⬝ᵥ a' = t := dotProduct_comm _ _
  have hs : 0 < a ⬝ᵥ (Q *ᵥ a) := by simpa using hQ.dotProduct_mulVec_pos ha
  have ht_hi : t ≤ 1 / (4 * n) := by
    rw [ht, ha', shallowCutDual, smul_dotProduct, smul_eq_mul,
      inv_mul_le_iff₀ (Real.sqrt_pos.mpr hs)]
    linarith [hxH]
  have htq : t ^ 2 ≤ q := by
    simpa only [star_trivial, hQd, hya, hda, mul_one, ← sq] using
      hQ.inv.star_dotProduct_mulVec_mul_le y d
  have ht_lo : -1 ≤ t := (abs_le.1 ((sq_le_one_iff_abs_le_one t).1 (htq.trans hxE))).1
  have hdQy : d ⬝ᵥ (Q⁻¹ *ᵥ y) = t := by
    rw [hQ.inv.isHermitian.isSymm.dotProduct_mulVec_comm, hQd, hya]
  simp only [shallowCutInv, ← hn_def, ← ha', smul_mulVec, add_mulVec, hW, mulVec_add, mulVec_smul,
    hQd, dotProduct_add, dotProduct_smul, add_dotProduct, smul_dotProduct, hda, had, hya,
    ← ht, ← hq, hdQy, smul_eq_mul]
  have h1 : n - 1 ≠ 0 := by linarith
  have h2 : n + 1 ≠ 0 := by linarith
  have h3 : n ^ 2 - 1 ≠ 0 := by nlinarith
  have h4 : 16 * n ^ 2 - 1 ≠ 0 := by nlinarith
  have h5 : 4 * n + 1 ≠ 0 := by linarith
  have hτinv_nn : 0 ≤ (16 * (n ^ 2 - 1)) / (16 * n ^ 2 - 1) := by
    apply div_nonneg <;> nlinarith
  have hcoef_nn : 0 ≤ 96 * n * (n + 1) / ((16 * n ^ 2 - 1) * (4 * n + 1)) := by
    apply div_nonneg <;> nlinarith
  have hprod_np : (t + 1) * (t - 1 / (4 * n)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  calc _ = 1 + (16 * (n ^ 2 - 1)) / (16 * n ^ 2 - 1) * (q - 1) +
          (96 * n * (n + 1) / ((16 * n ^ 2 - 1) * (4 * n + 1))) *
            ((t + 1) * (t - 1 / (4 * n))) := by
        have h0 : n ≠ 0 := by linarith
        field_simp; ring
    _ ≤ 1 := by
        have ha1 : (16 * (n ^ 2 - 1)) / (16 * n ^ 2 - 1) * (q - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hτinv_nn (sub_nonpos.2 hxE)
        have ha2 : (96 * n * (n + 1) / ((16 * n ^ 2 - 1) * (4 * n + 1))) *
            ((t + 1) * (t - 1 / (4 * n))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hcoef_nn hprod_np
        linarith

/-- Exact determinant of the `α = -1 / (4 n)` shallow-cut shape matrix (`n ≥ 2`). -/
theorem det_shallowCutShape {Q : Matrix ι ι ℝ} (hQ : Q.PosDef)
    {a : ι → ℝ} (ha : a ≠ 0) :
    (shallowCutShape Q a).det =
      ((16 * (Fintype.card ι : ℝ) ^ 2 - 1) / (16 * ((Fintype.card ι : ℝ) ^ 2 - 1))) ^
        Fintype.card ι *
      (1 - 6 * (Fintype.card ι : ℝ) /
        (((Fintype.card ι : ℝ) + 1) * (4 * (Fintype.card ι : ℝ) - 1))) * Q.det := by
  have hda := shallowCutDir_dotProduct_dual hQ ha
  set n : ℝ := (Fintype.card ι : ℝ)
  set τ : ℝ := (16 * n ^ 2 - 1) / (16 * (n ^ 2 - 1))
  set σ : ℝ := 6 * n / ((n + 1) * (4 * n - 1))
  have hQW : vecMulVec ((-σ) • shallowCutDir Q a) (shallowCutDual Q a) * Q =
      (-σ) • vecMulVec (shallowCutDir Q a) (shallowCutDir Q a) := by
    rw [vecMulVec_mul, ← mulVec_transpose, hQ.isHermitian.isSymm.eq, mulVec_shallowCutDual,
      smul_vecMulVec]
  have hshape : shallowCutShape Q a =
      τ • ((1 + vecMulVec ((-σ) • shallowCutDir Q a) (shallowCutDual Q a)) * Q) := by
    rw [Matrix.add_mul, Matrix.one_mul, hQW, neg_smul, ← sub_eq_add_neg]; rfl
  have had : shallowCutDual Q a ⬝ᵥ shallowCutDir Q a = 1 := by
    rw [dotProduct_comm]; exact hda
  rw [hshape, det_smul, det_mul, vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, had, smul_eq_mul]
  ring

omit [DecidableEq ι] in
/-- Trace bound for the exact shallow-cut shape: `trace Q' ≤ τ · trace Q`. -/
theorem trace_shallowCutShape_le (Q : Matrix ι ι ℝ) (a : ι → ℝ)
    (hn : 2 ≤ Fintype.card ι) :
    (shallowCutShape Q a).trace ≤
      ((16 * (Fintype.card ι : ℝ) ^ 2 - 1) / (16 * ((Fintype.card ι : ℝ) ^ 2 - 1))) *
        Q.trace := by
  have hn2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
  set n : ℝ := (Fintype.card ι : ℝ)
  set τ : ℝ := (16 * n ^ 2 - 1) / (16 * (n ^ 2 - 1))
  set σ : ℝ := 6 * n / ((n + 1) * (4 * n - 1))
  have hτ : 0 ≤ τ := by apply div_nonneg <;> nlinarith
  have hσ : 0 ≤ σ := by apply div_nonneg <;> nlinarith
  have hdd : 0 ≤ (vecMulVec (shallowCutDir Q a) (shallowCutDir Q a)).trace := by
    rw [Matrix.trace]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  change (τ • (Q - σ • vecMulVec (shallowCutDir Q a) (shallowCutDir Q a))).trace ≤ τ * Q.trace
  rw [trace_smul, trace_sub, trace_smul, smul_eq_mul, smul_eq_mul]
  have hprod : 0 ≤ τ * (σ * (vecMulVec (shallowCutDir Q a) (shallowCutDir Q a)).trace) :=
    mul_nonneg hτ (mul_nonneg hσ hdd)
  linarith

/-- Perturbed volume shrinkage factor for `p ≥ 2`:
`(1 + 3 / (64 p²)) ^ p · τ ^ p · (1 - σ) ≤ exp (-1 / (16 p))`. -/
theorem perturbed_shallowCut_ratio_le {p : ℕ} (hp : 2 ≤ p) :
    (1 + 3 / (64 * (p : ℝ) ^ 2)) ^ p *
      ((16 * (p : ℝ) ^ 2 - 1) / (16 * ((p : ℝ) ^ 2 - 1))) ^ p *
      (1 - 6 * (p : ℝ) / (((p : ℝ) + 1) * (4 * (p : ℝ) - 1))) ≤
      Real.exp (-1 / (16 * (p : ℝ))) := by
  rcases hp.eq_or_lt with rfl | hp3
  · -- `p = 2`: direct numerical bound `(1 + 3/256)^2 * (21/16)^2 * (3/7) < 0.76 < exp(-1/32)`
    have hexp : (31 / 32 : ℝ) ≤ Real.exp (-1 / (16 * (2 : ℝ))) := by
      have h := Real.add_one_le_exp (-1 / (16 * (2 : ℝ)))
      linarith
    have hnum : (1 + 3 / (64 * (2 : ℝ) ^ 2)) ^ 2 *
        ((16 * (2 : ℝ) ^ 2 - 1) / (16 * ((2 : ℝ) ^ 2 - 1))) ^ 2 *
        (1 - 6 * (2 : ℝ) / (((2 : ℝ) + 1) * (4 * (2 : ℝ) - 1))) ≤ 31 / 32 := by
      norm_num
    exact hnum.trans hexp
  · have hp3' : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    set n : ℝ := (p : ℝ)
    have h1 : (1 + 3 / (64 * n ^ 2)) ^ p ≤ Real.exp (3 / (64 * n)) := by
      have hb : 1 + 3 / (64 * n ^ 2) ≤ Real.exp (3 / (64 * n ^ 2)) := by
        linarith [Real.add_one_le_exp (3 / (64 * n ^ 2))]
      calc (1 + 3 / (64 * n ^ 2)) ^ p ≤ (Real.exp (3 / (64 * n ^ 2))) ^ p :=
            pow_le_pow_left₀ (by positivity) hb p
        _ = Real.exp (3 / (64 * n)) := by
            rw [← Real.exp_nat_mul]; congr 1; dsimp only [n]; field_simp
    have h2 : ((16 * n ^ 2 - 1) / (16 * (n ^ 2 - 1))) ^ p ≤
        Real.exp (15 * n / (16 * (n ^ 2 - 1))) := by
      have hnn : 0 < n ^ 2 - 1 := by nlinarith
      have hb : (16 * n ^ 2 - 1) / (16 * (n ^ 2 - 1)) ≤ Real.exp (15 / (16 * (n ^ 2 - 1))) := by
        have heq : (16 * n ^ 2 - 1) / (16 * (n ^ 2 - 1)) = 15 / (16 * (n ^ 2 - 1)) + 1 := by
          field_simp; ring
        rw [heq]; exact Real.add_one_le_exp _
      calc ((16 * n ^ 2 - 1) / (16 * (n ^ 2 - 1))) ^ p
            ≤ (Real.exp (15 / (16 * (n ^ 2 - 1)))) ^ p :=
              pow_le_pow_left₀ (div_nonneg (by nlinarith) (by nlinarith)) hb p
        _ = Real.exp (15 * n / (16 * (n ^ 2 - 1))) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
    have h3 : 1 - 6 * n / ((n + 1) * (4 * n - 1)) ≤
        Real.exp (-(6 * n / ((n + 1) * (4 * n - 1)))) := by
      linarith [Real.add_one_le_exp (-(6 * n / ((n + 1) * (4 * n - 1))))]
    have h3nn : 0 ≤ 1 - 6 * n / ((n + 1) * (4 * n - 1)) := by
      have hpos : 0 < (n + 1) * (4 * n - 1) := by nlinarith
      rw [sub_nonneg, div_le_one hpos]; nlinarith
    have hsum : 3 / (64 * n) + 15 * n / (16 * (n ^ 2 - 1)) +
        -(6 * n / ((n + 1) * (4 * n - 1))) ≤ -1 / (16 * n) := by
      have hd1 : 0 < 64 * n * (n ^ 2 - 1) * (4 * n - 1) := by
        have : 0 < n ^ 2 - 1 := by nlinarith
        have : 0 < 4 * n - 1 := by linarith
        positivity
      rw [← sub_nonpos]
      have hn0 : n ≠ 0 := by linarith
      have hm1 : n - 1 ≠ 0 := by linarith
      have hp1 : n + 1 ≠ 0 := by linarith
      have hn2 : n ^ 2 - 1 ≠ 0 := by nlinarith
      have h4n : 4 * n - 1 ≠ 0 := by linarith
      have heq : 3 / (64 * n) + 15 * n / (16 * (n ^ 2 - 1)) +
          -(6 * n / ((n + 1) * (4 * n - 1))) - -1 / (16 * n) =
          -(116 * n ^ 3 - 317 * n ^ 2 + 28 * n - 7) /
            (64 * n * (n ^ 2 - 1) * (4 * n - 1)) := by
        rw [eq_div_iff hd1.ne']
        have hs1 : 3 / (64 * n) * (64 * n * (n ^ 2 - 1) * (4 * n - 1)) =
            3 * (n ^ 2 - 1) * (4 * n - 1) := by
          have : 64 * n ≠ 0 := by positivity
          rw [mul_assoc (64 * n), ← mul_assoc (3 / (64 * n)),
            div_mul_cancel₀ _ this]; ring
        have hs2 : 15 * n / (16 * (n ^ 2 - 1)) * (64 * n * (n ^ 2 - 1) * (4 * n - 1)) =
            60 * n ^ 2 * (4 * n - 1) := by
          have : 16 * (n ^ 2 - 1) ≠ 0 := mul_ne_zero (by norm_num) hn2
          have hf : 64 * n * (n ^ 2 - 1) * (4 * n - 1) =
              (16 * (n ^ 2 - 1)) * (4 * n * (4 * n - 1)) := by ring
          rw [hf, ← mul_assoc, div_mul_cancel₀ _ this]; ring
        have hs3 : 6 * n / ((n + 1) * (4 * n - 1)) * (64 * n * (n ^ 2 - 1) * (4 * n - 1)) =
            384 * n ^ 2 * (n - 1) := by
          have : (n + 1) * (4 * n - 1) ≠ 0 := mul_ne_zero hp1 h4n
          have hf : 64 * n * (n ^ 2 - 1) * (4 * n - 1) =
              ((n + 1) * (4 * n - 1)) * (64 * n * (n - 1)) := by ring
          rw [hf, ← mul_assoc, div_mul_cancel₀ _ this]; ring
        have hs4 : (-1 / (16 * n)) * (64 * n * (n ^ 2 - 1) * (4 * n - 1)) =
            -4 * (n ^ 2 - 1) * (4 * n - 1) := by
          have : 16 * n ≠ 0 := by positivity
          have hf : 64 * n * (n ^ 2 - 1) * (4 * n - 1) =
              (16 * n) * (4 * (n ^ 2 - 1) * (4 * n - 1)) := by ring
          rw [hf, ← mul_assoc, div_mul_cancel₀ _ this]; ring
        rw [sub_mul, add_mul, add_mul, neg_mul, hs1, hs2, hs3, hs4]; ring
      rw [heq]
      apply div_nonpos_of_nonpos_of_nonneg _ hd1.le
      have hcub : 116 * n ^ 3 - 317 * n ^ 2 + 28 * n - 7 =
          116 * (n - 3) ^ 3 + 727 * (n - 3) ^ 2 + 1258 * (n - 3) + 356 := by ring
      have hd : 0 ≤ n - 3 := by linarith
      have hpos : 0 ≤ 116 * (n - 3) ^ 3 + 727 * (n - 3) ^ 2 + 1258 * (n - 3) + 356 := by
        positivity
      linarith
    calc (1 + 3 / (64 * n ^ 2)) ^ p *
          ((16 * n ^ 2 - 1) / (16 * (n ^ 2 - 1))) ^ p *
          (1 - 6 * n / ((n + 1) * (4 * n - 1)))
        ≤ Real.exp (3 / (64 * n)) * Real.exp (15 * n / (16 * (n ^ 2 - 1))) *
          Real.exp (-(6 * n / ((n + 1) * (4 * n - 1)))) := by
          have h12 := mul_le_mul h1 h2 (pow_nonneg (div_nonneg (by nlinarith) (by nlinarith)) _)
            (Real.exp_pos _).le
          exact mul_le_mul h12 h3 h3nn (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = Real.exp (3 / (64 * n) + 15 * n / (16 * (n ^ 2 - 1)) +
            -(6 * n / ((n + 1) * (4 * n - 1)))) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ Real.exp (-1 / (16 * n)) := Real.exp_le_exp.mpr hsum

/-- **Perturbed ellipsoid containment**: if `Q_new ⪰ (1 + 1 / (32 p²)) • Q_ex` and
`r₀² • 1 ≼ Q_ex` with `(64 p² + 1) · ‖c_new - c_ex‖² ≤ r₀² / (128 p²)`, then
`E(Q_ex, c_ex) ⊆ E(Q_new, c_new)`. -/
theorem ellipsoid_perturbed_subset {p : ℕ} (hp : 2 ≤ p)
    {Qex Qnew : Matrix (Fin p) (Fin p) ℝ} (hQex : Qex.PosDef) (hQnew : Qnew.PosDef)
    {cex cnew : Fin p → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hlo : ∀ u, (1 + 1 / (32 * (p : ℝ) ^ 2)) * (u ⬝ᵥ (Qex *ᵥ u)) ≤ u ⬝ᵥ (Qnew *ᵥ u))
    (hball : ∀ u, r₀ ^ 2 * (u ⬝ᵥ u) ≤ u ⬝ᵥ (Qex *ᵥ u))
    (hc : (64 * (p : ℝ) ^ 2 + 1) * ((cnew - cex) ⬝ᵥ (cnew - cex)) ≤
      r₀ ^ 2 / (128 * (p : ℝ) ^ 2)) :
    ellipsoid Qex cex ⊆ ellipsoid Qnew cnew := by
  intro x hx
  rw [mem_ellipsoid] at hx ⊢
  set n : ℝ := (p : ℝ)
  have hn2 : (2 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hp
  set κ : ℝ := 1 + 1 / (32 * n ^ 2)
  set κ₁ : ℝ := 1 + 1 / (64 * n ^ 2)
  have hκ_pos : 0 < κ := by positivity
  have hκ₁_pos : 0 < κ₁ := by positivity
  have hinv_le : ∀ z, z ⬝ᵥ (Qnew⁻¹ *ᵥ z) ≤ κ⁻¹ * (z ⬝ᵥ (Qex⁻¹ *ᵥ z)) := fun z => by
    have h := posDef_inv_le_inv (hQex.smul hκ_pos) hQnew (fun u => by
      simpa [smul_mulVec, dotProduct_smul, smul_eq_mul] using hlo u) z
    have hsmul : (κ • Qex)⁻¹ = κ⁻¹ • Qex⁻¹ := by
      refine inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hκ_pos.ne', one_smul,
        nonsing_inv_mul _ ((isUnit_iff_isUnit_det Qex).mp hQex.isUnit)]
    simpa [hsmul, smul_mulVec, dotProduct_smul, smul_eq_mul] using h
  have hQex_inv_le : ∀ z, z ⬝ᵥ (Qex⁻¹ *ᵥ z) ≤ (r₀ ^ 2)⁻¹ * (z ⬝ᵥ z) := fun z => by
    have h := posDef_inv_le_inv (PosDef.sq_smul_one hr₀.ne') hQex (fun u => by
      simpa [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using hball u) z
    have hsmul : ((r₀ ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ = (r₀ ^ 2)⁻¹ • 1 := by
      refine inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, Matrix.one_mul, inv_mul_cancel₀ (pow_ne_zero 2 hr₀.ne'), one_smul]
    simpa [hsmul, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using h
  set u := x - cex
  set δ := cnew - cex
  have hsub : x - cnew = u - δ := by simp [u, δ]
  -- Quadratic form Cauchy–Schwarz: `(u - δ)ᵀ M (u - δ) ≤ (1 + ε) uᵀ M u + (1 + 1/ε) δᵀ M δ`
  have htri : (u - δ) ⬝ᵥ (Qex⁻¹ *ᵥ (u - δ)) ≤
      κ₁ * (u ⬝ᵥ (Qex⁻¹ *ᵥ u)) + (64 * n ^ 2 + 1) * (δ ⬝ᵥ (Qex⁻¹ *ᵥ δ)) := by
    set eps : ℝ := 1 / (64 * n ^ 2)
    have heps : 0 < eps := by positivity
    have hnn : 0 ≤ (eps • u + δ) ⬝ᵥ (Qex⁻¹ *ᵥ (eps • u + δ)) := by
      simpa using hQex.inv.posSemidef.dotProduct_mulVec_nonneg (eps • u + δ)
    have hsym : u ⬝ᵥ (Qex⁻¹ *ᵥ δ) = δ ⬝ᵥ (Qex⁻¹ *ᵥ u) :=
      hQex.inv.isHermitian.isSymm.dotProduct_mulVec_comm
    have hexp1 : (eps • u + δ) ⬝ᵥ (Qex⁻¹ *ᵥ (eps • u + δ)) =
        eps ^ 2 * (u ⬝ᵥ (Qex⁻¹ *ᵥ u)) + 2 * eps * (u ⬝ᵥ (Qex⁻¹ *ᵥ δ)) +
          δ ⬝ᵥ (Qex⁻¹ *ᵥ δ) := by
      simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, hsym]; ring
    have hexp2 : (u - δ) ⬝ᵥ (Qex⁻¹ *ᵥ (u - δ)) =
        u ⬝ᵥ (Qex⁻¹ *ᵥ u) - 2 * (u ⬝ᵥ (Qex⁻¹ *ᵥ δ)) + δ ⬝ᵥ (Qex⁻¹ *ᵥ δ) := by
      simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, hsym]; ring
    have hdiv := div_nonneg (hexp1 ▸ hnn) heps.le
    have h3 : (eps ^ 2 * (u ⬝ᵥ (Qex⁻¹ *ᵥ u)) + 2 * eps * (u ⬝ᵥ (Qex⁻¹ *ᵥ δ)) +
        δ ⬝ᵥ (Qex⁻¹ *ᵥ δ)) / eps =
        eps * (u ⬝ᵥ (Qex⁻¹ *ᵥ u)) + 2 * (u ⬝ᵥ (Qex⁻¹ *ᵥ δ)) +
          (64 * n ^ 2) * (δ ⬝ᵥ (Qex⁻¹ *ᵥ δ)) := by
      simp only [eps]; field_simp
    rw [h3] at hdiv
    rw [hexp2]
    dsimp only [κ₁, eps] at *
    linarith
  have hδQ : (64 * n ^ 2 + 1) * (δ ⬝ᵥ (Qex⁻¹ *ᵥ δ)) ≤ 1 / (128 * n ^ 2) := by
    calc (64 * n ^ 2 + 1) * (δ ⬝ᵥ (Qex⁻¹ *ᵥ δ))
        ≤ (64 * n ^ 2 + 1) * ((r₀ ^ 2)⁻¹ * (δ ⬝ᵥ δ)) :=
          mul_le_mul_of_nonneg_left (hQex_inv_le δ) (by positivity)
      _ = (r₀ ^ 2)⁻¹ * ((64 * n ^ 2 + 1) * (δ ⬝ᵥ δ)) := by ring
      _ ≤ (r₀ ^ 2)⁻¹ * (r₀ ^ 2 / (128 * n ^ 2)) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = 1 / (128 * n ^ 2) := by field_simp
  rw [hsub]
  calc (u - δ) ⬝ᵥ (Qnew⁻¹ *ᵥ (u - δ))
      ≤ κ⁻¹ * ((u - δ) ⬝ᵥ (Qex⁻¹ *ᵥ (u - δ))) := hinv_le (u - δ)
    _ ≤ κ⁻¹ * (κ₁ * (u ⬝ᵥ (Qex⁻¹ *ᵥ u)) + (64 * n ^ 2 + 1) * (δ ⬝ᵥ (Qex⁻¹ *ᵥ δ))) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.2 hκ_pos.le)
    _ ≤ κ⁻¹ * (κ₁ * 1 + 1 / (128 * n ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hκ_pos.le)
        nlinarith [hx]
    _ ≤ 1 := by
        rw [inv_mul_le_iff₀ hκ_pos, mul_one]
        dsimp only [κ, κ₁]
        have : 0 < 128 * n ^ 2 := by positivity
        have : 1 / (64 * n ^ 2) + 1 / (128 * n ^ 2) ≤ 1 / (32 * n ^ 2) := by
          rw [show (1 : ℝ) / (64 * n ^ 2) + 1 / (128 * n ^ 2) = 3 / (128 * n ^ 2) by
            field_simp; ring]
          rw [show (1 : ℝ) / (32 * n ^ 2) = 4 / (128 * n ^ 2) by field_simp; ring]
          gcongr; norm_num
        linarith

/-- Perturbed determinant shrinkage: if `Q_new ≼ (1 + 3 / (64 p²)) • Q_ex`, then
`Q_new.det ≤ exp (-1 / (16 p)) * Q.det`. -/
theorem det_perturbed_shallowCut_le {p : ℕ} (hp : 2 ≤ p)
    {Q Qnew : Matrix (Fin p) (Fin p) ℝ} (hQ : Q.PosDef) (hQnew : Qnew.PosDef)
    {a : Fin p → ℝ} (ha : a ≠ 0)
    (hhi : ∀ u, u ⬝ᵥ (Qnew *ᵥ u) ≤
      (1 + 3 / (64 * (p : ℝ) ^ 2)) * (u ⬝ᵥ (shallowCutShape Q a *ᵥ u))) :
    Qnew.det ≤ Real.exp (-1 / (16 * (p : ℝ))) * Q.det := by
  have hQex := posDef_shallowCutShape hQ ha (by simpa using hp)
  have hsc_pos : (0 : ℝ) < 1 + 3 / (64 * (p : ℝ) ^ 2) := by positivity
  have hdet_le := posDef_det_le_det hQnew (hQex.smul hsc_pos) fun u => by
    simpa [smul_mulVec, dotProduct_smul, smul_eq_mul] using hhi u
  rw [det_smul, Fintype.card_fin, det_shallowCutShape hQ ha,
    Fintype.card_fin] at hdet_le
  have hratio := perturbed_shallowCut_ratio_le hp
  have hdet_pos := hQ.det_pos
  calc Qnew.det ≤ (1 + 3 / (64 * (p : ℝ) ^ 2)) ^ p *
        (((16 * (p : ℝ) ^ 2 - 1) / (16 * ((p : ℝ) ^ 2 - 1))) ^ p *
          (1 - 6 * (p : ℝ) / (((p : ℝ) + 1) * (4 * (p : ℝ) - 1))) * Q.det) := hdet_le
    _ = ((1 + 3 / (64 * (p : ℝ) ^ 2)) ^ p *
          ((16 * (p : ℝ) ^ 2 - 1) / (16 * ((p : ℝ) ^ 2 - 1))) ^ p *
          (1 - 6 * (p : ℝ) / (((p : ℝ) + 1) * (4 * (p : ℝ) - 1)))) * Q.det := by ring
    _ ≤ Real.exp (-1 / (16 * (p : ℝ))) * Q.det :=
        mul_le_mul_of_nonneg_right hratio hdet_pos.le

/-- Elementary exponential bounds `2 ^ k ≤ exp k` and `exp k ≤ 4 ^ k` for `k : ℕ`, avoiding
numerical `Real.log 2` calculations in volume and trace bounds. -/
theorem two_pow_le_exp_nat (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) h2 k
    _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

/-- Elementary upper bound `exp k ≤ 4 ^ k` for `k : ℕ`. -/
theorem exp_nat_le_four_pow (k : ℕ) : Real.exp (k : ℝ) ≤ (4 : ℝ) ^ k := by
  have h4 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
  calc Real.exp (k : ℝ) = (Real.exp 1) ^ k := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ (4 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos 1).le h4 k

end ShallowCut

end Papers.arxiv_2410_14272
