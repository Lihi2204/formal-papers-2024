module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Suk, Ethan Patrick White, "A note on
   the no-$(d+2)$-on-a-sphere problem", arXiv:2412.02866 (v1), https://arxiv.org/abs/2412.02866v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2412_02866.Defs

import Mathlib.Data.Int.Interval
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Papers.arxiv_2412_02866.ChernoffAndQuadratic

/-!
# Lattice Points on $k$-Spheres and Finite Spherical Trace Covers

This module formalizes the $n^{k - 1 + c / \log_2 \log_2 n}$ upper bound on the number of points
of the $d$-dimensional lattice cube $[n]^d$ lying on a $k$-sphere in $\mathbb{R}^d$ ($1 \le k \le
d - 1$), circumscribed $k$-sphere uniqueness, finite trace-covering families for $(d - 2)$-spheres
and general-position spheres, and the $k = 0$ boundary counterexample, for Andrew Suk and Ethan
Patrick White, *"A note on the no-$(d+2)$-on-a-sphere problem"* (`arXiv:2412.02866v1`), under
standard Lean axioms.

1. **Lattice-cube slices (`latticeCubeSlice`)**: finite intersections $[n]^d \cap S$ with
   membership, monotonicity, and decidable-filter bridge lemmas.
2. **Planar circle base case $k = 1$ (`exists_isKSphere_one_latticeCube_bound`)**: orthogonalizing
   two integer difference vectors in the $2$-plane of a $1$-sphere $S$ with $|[n]^d \cap S| \ge 3$
   injects $[n]^d \cap S$ into $v^2 + \Delta u^2 = M$ ($1 \le \Delta \le d^2 n^4$, $1 \le M \le
   5 d^4 n^8$), yielding $|[n]^d \cap S| \le n^{c / \log_2 \log_2 n}$.
3. **General $k$-sphere bound (`exists_isKSphere_latticeCube_bound`)**: coordinate-hyperplane
   slicing induction over $1 \le k \le d - 1$ via `exists_coord_slice_isKSphere_dichotomy` yields
   $|[n]^d \cap S| \le n^{k - 1 + c / \log_2 \log_2 n}$ with a single constant $c = c(d) > 0$.
4. **Circumscribed $k$-sphere uniqueness and finite trace covers**:
   `eq_of_isKSphere_of_affineIndependent`, `exists_isKSphere_sub_two_cover` ($\le d n^{d^2}$), and
   `exists_genPos_isSphere_cover` ($\le n^{d(d+1)}$).
5. **Boundary sharpness at $k = 0$ (`not_isKSphere_zero_latticeCube_bound`)**: any two distinct
   points of $[n]^d$ form a $0$-sphere violating $n^{-1 + c / \log_2 \log_2 n}$ for large $n$.

## Main declarations

* `Papers.arxiv_2412_02866.latticeCubeSlice`, `Papers.arxiv_2412_02866.mem_latticeCubeSlice`,
  `Papers.arxiv_2412_02866.latticeCubeSlice_subset_latticeCube`,
  `Papers.arxiv_2412_02866.filter_mem_latticeCube_eq_latticeCubeSlice`: $[n]^d \cap S$ API.
* `Papers.arxiv_2412_02866.exists_isKSphere_one_latticeCube_bound`,
  `Papers.arxiv_2412_02866.exists_isKSphere_latticeCube_bound`: $1$-sphere and $k$-sphere bounds.
* `Papers.arxiv_2412_02866.eq_of_isKSphere_of_affineIndependent`,
  `Papers.arxiv_2412_02866.exists_isKSphere_sub_two_cover`,
  `Papers.arxiv_2412_02866.exists_genPos_isSphere_cover`: $k$-sphere uniqueness and trace covers.
* `Papers.arxiv_2412_02866.not_isKSphere_zero_latticeCube_bound`: $k = 0$ counterexample.

## Source correspondence

From `main.tex` (`arXiv:2412.02866v1`), Section
`\label{proofhigherD}`:

* Lemma `\label{simplepoorCircles}` (lines 201--204, citing Sheffer 2016, Lemma 3.2; Iwaniec 1997,
  Section 11.2, Equation 11.9; Shelestunova 2010, Theorem 2):
  `exists_isKSphere_one_latticeCube_bound` and `exists_isKSphere_latticeCube_bound`.
* Finite union-bound trace reductions for $(d - 2)$-spheres (lines 239--243) and general-position
  spheres (lines 255--256): `exists_isKSphere_sub_two_cover` and `exists_genPos_isSphere_cover`.

## Formalization Notes

In `arXiv:2412.02866v1`, Lemma `\label{simplepoorCircles}` (lines 201--204, citing A. Sheffer,
*Discrete Analysis* (2016), Lemma 3.2) states the bound $n^{k - 1 + c / \log \log n}$ for $d \ge 2$
and $k \le d - 1$ without specifying $1 \le k$ (alongside the standard $n \ge 3$ domain for the
iterated base-$2$ logarithm $\log_2 \log_2 n$). Because a $0$-sphere is a pair of distinct points
(`main.tex`, line 65), any two distinct points of $[n]^d$ form a $0$-sphere $S$ with
$|[n]^d \cap S| = 2$, whereas $n^{0 - 1 + c / \log_2 \log_2 n} \le 1 < 2$ for all sufficiently
large $n$ (`not_isKSphere_zero_latticeCube_bound`; in `main.tex`, Lemma `\label{simplepoorCircles}`
is invoked at line 240 for $k = d - 2$ with $d \ge 3$, where $1 \le k$ holds). Including $1 \le k$
restores the lemma unconditionally (`exists_isKSphere_latticeCube_bound`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2412_02866

/-! ### 1. Lattice-Cube Slice API -/

/-- The finite intersection $[n]^d \cap S$ of the $d$-dimensional Euclidean lattice cube with an
arbitrary set $S \subseteq \mathbb{R}^d$. -/
noncomputable def latticeCubeSlice (d n : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  @Finset.filter _ (· ∈ S) (Classical.decPred _) (latticeCube d n)

/-- Definitional unfolding of `latticeCubeSlice`. -/
theorem latticeCubeSlice_def (d n : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    latticeCubeSlice d n S =
      @Finset.filter _ (· ∈ S) (Classical.decPred _) (latticeCube d n) := by rfl

/-- Membership in `latticeCubeSlice d n S` holds iff the point belongs to `latticeCube d n` and
lies in `S`. -/
@[simp, grind =]
theorem mem_latticeCubeSlice {d n : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ latticeCubeSlice d n S ↔ p ∈ latticeCube d n ∧ p ∈ S := by
  rw [latticeCubeSlice_def]
  exact @Finset.mem_filter _ (· ∈ S) (Classical.decPred _) (latticeCube d n) p

/-- Every lattice-cube slice is a subset of `latticeCube d n`. -/
theorem latticeCubeSlice_subset_latticeCube (d n : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    latticeCubeSlice d n S ⊆ latticeCube d n := fun _ hp ↦ (mem_latticeCubeSlice.mp hp).1

/-- As a set in $\mathbb{R}^d$, `latticeCubeSlice d n S` is contained in `S`. -/
theorem coe_latticeCubeSlice_subset (d n : ℕ) (S : Set (EuclideanSpace ℝ (Fin d))) :
    (latticeCubeSlice d n S : Set (EuclideanSpace ℝ (Fin d))) ⊆ S :=
  fun _ hp ↦ (mem_latticeCubeSlice.mp hp).2

/-- Set-inclusion monotonicity of `latticeCubeSlice` in the sliced set `S`. -/
theorem latticeCubeSlice_mono {d n : ℕ} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))} (h : S₁ ⊆ S₂) :
    latticeCubeSlice d n S₁ ⊆ latticeCubeSlice d n S₂ := fun _ hp ↦
  mem_latticeCubeSlice.mpr ⟨(mem_latticeCubeSlice.mp hp).1, h (mem_latticeCubeSlice.mp hp).2⟩

/-- Bridge identifying `(latticeCube d n).filter (· ∈ S)` with `latticeCubeSlice d n S` for any
`DecidablePred (· ∈ S)` instance. -/
theorem filter_mem_latticeCube_eq_latticeCubeSlice (d n : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin d))) [DecidablePred (· ∈ S)] :
    (latticeCube d n).filter (· ∈ S) = latticeCubeSlice d n S := by ext p; simp

private lemma latticeCubeSlice_empty (d n : ℕ) :
    latticeCubeSlice d n (∅ : Set (EuclideanSpace ℝ (Fin d))) = ∅ := by ext p; simp

private lemma card_latticeCubeSlice_singleton_le (d n : ℕ) (p : EuclideanSpace ℝ (Fin d)) :
    #(latticeCubeSlice d n ({p} : Set (EuclideanSpace ℝ (Fin d)))) ≤ 1 :=
  (Finset.card_le_card (t := {p}) fun _ hx ↦
    by simpa using (mem_latticeCubeSlice.mp hx).2).trans (by simp)

/-! ### 2. Base Case $k = 1$: Circles in $\mathbb{R}^d$ via Binary Quadratic Forms -/

private lemma logb_two_logb_two_pos_and_ratio_ge_one {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.logb 2 (Real.logb 2 (n : ℝ)) ∧
      1 ≤ Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) := by
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hexp_inv : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2))⁻¹ := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h; linarith
    have hexp_le2 : Real.exp (1 / 2) ≤ 2 := by
      have hep : 0 < Real.exp (1 / 2) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_right hexp_inv (by positivity : 0 ≤ 2 * Real.exp (1 / 2))
      rw [show (Real.exp (1 / 2))⁻¹ * (2 * Real.exp (1 / 2)) =
        2 * ((Real.exp (1 / 2))⁻¹ * Real.exp (1 / 2)) by ring, inv_mul_cancel₀ hep.ne'] at hmul
      linarith
    exact (Real.log_exp (1 / 2)).symm.le.trans (Real.log_le_log (Real.exp_pos _) hexp_le2)
  set u : ℝ := Real.logb 2 (n : ℝ)
  have hu_gt_one : 1 < u := by
    change 1 < Real.logb 2 (n : ℝ)
    rw [Real.logb, one_lt_div hlog2_pos]
    exact Real.log_lt_log zero_lt_two (by linarith)
  have hu_pos : 0 < u := by linarith
  have hlogu_pos : 0 < Real.log u := Real.log_pos hu_gt_one
  have hlogbu_pos : 0 < Real.logb 2 u := by rw [Real.logb]; exact div_pos hlogu_pos hlog2_pos
  refine ⟨hlogbu_pos, (one_le_div hlogbu_pos).mpr ?_⟩
  have hexp_ge_two : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog_le : Real.log u ≤ u / 2 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hu_pos (Real.exp_pos 1))
    rw [Real.log_div hu_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    linarith [div_le_div_of_nonneg_left hu_pos.le zero_lt_two hexp_ge_two]
  rw [Real.logb]
  calc
    Real.log u / Real.log 2 ≤ Real.log u / (1 / 2) :=
      div_le_div_of_nonneg_left hlogu_pos.le (by norm_num) hlog2_ge_half
    _ = 2 * Real.log u := by ring
    _ ≤ u := by linarith

private lemma two_rpow_le_rpow_div_logb_logb {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    (2 : ℝ) ^ c ≤ (n : ℝ) ^ (c / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
  obtain ⟨_, hratio⟩ := logb_two_logb_two_pos_and_ratio_ge_one hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  calc
    (2 : ℝ) ^ c = (2 : ℝ) ^ (c * 1) := by rw [mul_one]
    _ ≤ (2 : ℝ) ^ (c * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)))) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left hratio hc)
    _ = ((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (c / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
      rw [← Real.rpow_mul zero_le_two]; congr 1; ring
    _ = (n : ℝ) ^ (c / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
      rw [Real.rpow_logb zero_lt_two (by norm_num) hn_pos]

private lemma inner_intToEuclidean (d : ℕ) (x y : Fin d → ℤ) :
    inner ℝ (intToEuclidean d x) (intToEuclidean d y) = ((∑ i : Fin d, x i * y i : ℤ) : ℝ) := by
  rw [PiLp.inner_apply, Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma two_mul_inner_center_sub_eq_norm_sq {d : ℕ}
    {p₀ p c₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hp₀ : dist p₀ c₀ = r) (hp : dist p c₀ = r) :
    2 * inner ℝ (c₀ - p₀) (p - p₀) = ‖p - p₀‖ ^ 2 := by
  have hp₀_sq : ‖c₀ - p₀‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm, dist_comm, hp₀]
  have hp_sq : ‖(p - p₀) - (c₀ - p₀)‖ ^ 2 = r ^ 2 := by
    rw [show (p - p₀) - (c₀ - p₀) = p - c₀ by abel, ← dist_eq_norm, hp]
  rw [norm_sub_sq_real, real_inner_comm] at hp_sq; linarith

private lemma orthogonal_decomp_plane {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u₁ u₂ u : V} {A B Δ : ℝ} (hA : A ≠ 0)
    (h11 : inner ℝ u₁ u₁ = A) (h12 : inner ℝ u₁ u₂ = B) (h22 : inner ℝ u₂ u₂ = (Δ + B ^ 2) / A)
    (hu : ∃ α β : ℝ, u = α • u₁ + β • u₂) :
    let w₂ := A • u₂ - B • u₁
    (A * Δ) • u = (Δ * inner ℝ u u₁) • u₁ + (inner ℝ u w₂) • w₂ := by
  intro w₂
  obtain ⟨α, β, rfl⟩ := hu
  have h21 : inner ℝ u₂ u₁ = B := by rw [real_inner_comm, h12]
  have hw1 : inner ℝ (α • u₁ + β • u₂) u₁ = α * A + β * B := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h11, h21]
  have hw2 : inner ℝ (α • u₁ + β • u₂) w₂ = β * Δ := by
    simp only [w₂, inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [h11, h12, h21, h22]; field_simp [hA]; ring
  rw [hw1, hw2]; dsimp only [w₂]; module

private lemma int_gram_bounds {d n : ℕ} {x₀ x₁ x₂ : Fin d → ℤ}
    (hx₀ : x₀ ∈ intGridCube d n) (hx₁ : x₁ ∈ intGridCube d n) (hx₂ : x₂ ∈ intGridCube d n)
    (hA_pos : 1 ≤ ∑ i : Fin d, (x₁ i - x₀ i) ^ 2)
    (hC_pos : 1 ≤ ∑ i : Fin d, (x₂ i - x₀ i) ^ 2)
    (hΔ_pos : 1 ≤ (∑ i : Fin d, (x₁ i - x₀ i) ^ 2) * (∑ i : Fin d, (x₂ i - x₀ i) ^ 2) -
        (∑ i : Fin d, (x₁ i - x₀ i) * (x₂ i - x₀ i)) ^ 2) :
    let A : ℤ := ∑ i : Fin d, (x₁ i - x₀ i) ^ 2
    let B : ℤ := ∑ i : Fin d, (x₁ i - x₀ i) * (x₂ i - x₀ i)
    let C : ℤ := ∑ i : Fin d, (x₂ i - x₀ i) ^ 2
    let Δ : ℤ := A * C - B ^ 2
    let M : ℤ := A ^ 2 * (C - B) ^ 2 + Δ * A ^ 2
    1 ≤ M ∧ M ≤ 5 * (d : ℤ) ^ 4 * (n : ℤ) ^ 8 := by
  intro A B C Δ M
  rw [mem_intGridCube] at hx₀ hx₁ hx₂
  set K : ℤ := (d : ℤ) * (n : ℤ) ^ 2
  have hK_nn : 0 ≤ K := by positivity
  have hcoord₁ : ∀ i : Fin d, |x₁ i - x₀ i| ≤ (n : ℤ) := fun i ↦ by
    have := hx₀ i; have := hx₁ i; exact abs_le.mpr ⟨by omega, by omega⟩
  have hcoord₂ : ∀ i : Fin d, |x₂ i - x₀ i| ≤ (n : ℤ) := fun i ↦ by
    have := hx₀ i; have := hx₂ i; exact abs_le.mpr ⟨by omega, by omega⟩
  have hA_le : A ≤ K :=
    (Finset.sum_le_sum (g := fun _ : Fin d ↦ (n : ℤ) ^ 2) fun i _ ↦ by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoord₁ i) 2).trans (by simp [K])
  have hC_le : C ≤ K :=
    (Finset.sum_le_sum (g := fun _ : Fin d ↦ (n : ℤ) ^ 2) fun i _ ↦ by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcoord₂ i) 2).trans (by simp [K])
  have hB_abs : |B| ≤ K :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (g := fun _ : Fin d ↦ (n : ℤ) ^ 2) fun i _ ↦ by
        rw [abs_mul, sq]
        exact mul_le_mul (hcoord₁ i) (hcoord₂ i) (abs_nonneg _) (by positivity)).trans
        (by simp [K]))
  have hB_bounds : -K ≤ B ∧ B ≤ K := abs_le.mp hB_abs
  have hCB_sq : (C - B) ^ 2 ≤ 4 * K ^ 2 := by nlinarith
  have hA_sq_le : A ^ 2 ≤ K ^ 2 := by nlinarith
  have hΔ_le : Δ ≤ K ^ 2 := by
    have hAC : A * C ≤ K ^ 2 := by nlinarith
    have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
    dsimp only [Δ]; linarith
  refine ⟨by dsimp only [M]; nlinarith [sq_nonneg (C - B)], ?_⟩
  calc
    M = A ^ 2 * (C - B) ^ 2 + Δ * A ^ 2 := rfl
    _ ≤ K ^ 2 * (4 * K ^ 2) + K ^ 2 * K ^ 2 := add_le_add
        (mul_le_mul hA_sq_le hCB_sq (sq_nonneg _) (sq_nonneg K))
        (mul_le_mul hΔ_le hA_sq_le (by positivity) (sq_nonneg K))
    _ = 5 * (d : ℤ) ^ 4 * (n : ℤ) ^ 8 := by dsimp only [K]; ring

/-- For every ambient dimension $d \ge 2$, there exists a constant $c \ge 2$ such that for every
$n \ge 3$ and every $1$-sphere $S \subseteq \mathbb{R}^d$, the intersection $[n]^d \cap S$ has
cardinality at most $n^{c / \log_2 \log_2 n}$. -/
theorem exists_isKSphere_one_latticeCube_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ c : ℝ, 2 ≤ c ∧ ∀ {n : ℕ}, 3 ≤ n →
      ∀ {S : Set (EuclideanSpace ℝ (Fin d))}, IsKSphere d 1 S →
        (#(latticeCubeSlice d n S) : ℝ) ≤
          (n : ℝ) ^ (c / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
  have hB_pos : 1 ≤ 5 * d ^ 4 := by
    have hd1 : 1 ≤ d ^ 4 := Nat.one_le_pow 4 d (by omega)
    omega
  obtain ⟨c₀, _, hc₀_bound⟩ :=
    exists_quadNormSolutions_rpow_bound (5 * d ^ 4) 8 hB_pos (by decide)
  let c : ℝ := max 2 c₀
  refine ⟨c, le_max_left 2 c₀, fun {n} hn {S} hS ↦ ?_⟩
  obtain ⟨hlogb_pos, _⟩ := logb_two_logb_two_pos_and_ratio_ge_one hn
  by_cases hcard3 : #(latticeCubeSlice d n S) < 3
  · have hle4 : (#(latticeCubeSlice d n S) : ℝ) ≤ (2 : ℝ) ^ (2 : ℝ) := by
      have hle2 : (#(latticeCubeSlice d n S) : ℝ) ≤ 2 := by exact_mod_cast (by omega : _ ≤ 2)
      norm_num at *; linarith
    exact hle4.trans ((Real.rpow_le_rpow_of_exponent_le one_le_two (le_max_left 2 c₀)).trans
      (two_rpow_le_rpow_div_logb_logb hn (by linarith [le_max_left 2 c₀])))
  · push Not at hcard3
    obtain ⟨p₀, hp₀_sl, p₁, hp₁_sl, p₂, hp₂_sl, hp₀₁, hp₀₂, hp₁₂⟩ :=
      Finset.two_lt_card.mp (by omega : 2 < #(latticeCubeSlice d n S))
    obtain ⟨hp₀_cube, hp₀_S⟩ := mem_latticeCubeSlice.mp hp₀_sl
    obtain ⟨hp₁_cube, hp₁_S⟩ := mem_latticeCubeSlice.mp hp₁_sl
    obtain ⟨hp₂_cube, hp₂_S⟩ := mem_latticeCubeSlice.mp hp₂_sl
    obtain ⟨x₀, hx₀, rfl⟩ := mem_latticeCube.mp hp₀_cube
    obtain ⟨x₁, hx₁, rfl⟩ := mem_latticeCube.mp hp₁_cube
    obtain ⟨x₂, hx₂, rfl⟩ := mem_latticeCube.mp hp₂_cube
    obtain ⟨W, c₀_pt, r, hc₀W, hdimW, hr, hS_eq⟩ := isKSphere_iff.mp hS
    rw [hS_eq] at hp₀_S hp₁_S hp₂_S
    obtain ⟨hp₀W, hp₀_sph⟩ := hp₀_S
    obtain ⟨hp₁W, hp₁_sph⟩ := hp₁_S
    obtain ⟨hp₂W, hp₂_sph⟩ := hp₂_S
    rw [Metric.mem_sphere] at hp₀_sph hp₁_sph hp₂_sph
    have hnot_col : ¬ Collinear ℝ
        ({intToEuclidean d x₀, intToEuclidean d x₁, intToEuclidean d x₂} :
          Set (EuclideanSpace ℝ (Fin d))) :=
      not_collinear_of_mem_isSphere (isSphere_iff.mpr ⟨c₀_pt, r, hr, rfl⟩)
        hp₀_sph hp₁_sph hp₂_sph hp₀₁ hp₀₂ hp₁₂
    have hrange3 : Set.range ![intToEuclidean d x₀, intToEuclidean d x₁, intToEuclidean d x₂] =
        ({intToEuclidean d x₀, intToEuclidean d x₁, intToEuclidean d x₂} :
          Set (EuclideanSpace ℝ (Fin d))) := by
      ext y
      simp only [Set.mem_range, Matrix.cons_val_fin_one, Fin.exists_fin_succ,
        Matrix.cons_val_zero, Matrix.cons_val_succ, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have haff3 : AffineIndependent ℝ
        ![intToEuclidean d x₀, intToEuclidean d x₁, intToEuclidean d x₂] :=
      affineIndependent_iff_not_collinear.mpr (hrange3.symm ▸ hnot_col)
    let v₁ : Fin d → ℤ := x₁ - x₀
    let v₂ : Fin d → ℤ := x₂ - x₀
    let u₁ : EuclideanSpace ℝ (Fin d) := intToEuclidean d v₁
    let u₂ : EuclideanSpace ℝ (Fin d) := intToEuclidean d v₂
    have hu₁_eq : u₁ = intToEuclidean d x₁ - intToEuclidean d x₀ := intToEuclidean_sub d x₁ x₀
    have hu₂_eq : u₂ = intToEuclidean d x₂ - intToEuclidean d x₀ := intToEuclidean_sub d x₂ x₀
    have hu₁_W : u₁ ∈ W.direction := hu₁_eq ▸ W.vsub_mem_direction hp₁W hp₀W
    have hu₂_W : u₂ ∈ W.direction := hu₂_eq ▸ W.vsub_mem_direction hp₂W hp₀W
    have hspan_eq : Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin d))) = W.direction := by
      have hvspan_le : vectorSpan ℝ
          ({intToEuclidean d x₀, intToEuclidean d x₁, intToEuclidean d x₂} :
            Set (EuclideanSpace ℝ (Fin d))) ≤
          Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [vectorSpan_eq_span_vsub_set_right ℝ (by simp : intToEuclidean d x₀ ∈ _),
          Submodule.span_le]
        rintro u ⟨y, hy, rfl⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl | rfl
        · simp
        · dsimp only [vsub_eq_sub]; rw [← hu₁_eq]; exact Submodule.subset_span (by simp)
        · dsimp only [vsub_eq_sub]; rw [← hu₂_eq]; exact Submodule.subset_span (by simp)
      have hspan_le_W : Submodule.span ℝ ({u₁, u₂} : Set (EuclideanSpace ℝ (Fin d))) ≤
          W.direction := by
        rw [Submodule.span_le]; rintro u (rfl | rfl) <;> assumption
      have hfr_vspan : Module.finrank ℝ (vectorSpan ℝ
          ({intToEuclidean d x₀, intToEuclidean d x₁, intToEuclidean d x₂} :
            Set (EuclideanSpace ℝ (Fin d)))) = 2 := by
        rw [← hrange3]; exact haff3.finrank_vectorSpan (by simp)
      apply Submodule.eq_of_le_of_finrank_eq hspan_le_W
      have hle1 := Submodule.finrank_mono hvspan_le
      have hle2 := Submodule.finrank_mono hspan_le_W
      omega
    have hmem_W_decomp : ∀ u ∈ W.direction, ∃ α β : ℝ, u = α • u₁ + β • u₂ := by
      intro u hu
      rw [← hspan_eq, Submodule.mem_span_insert] at hu
      obtain ⟨α, z, hz, rfl⟩ := hu
      obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hz
      exact ⟨α, β, rfl⟩
    let A : ℤ := ∑ i : Fin d, v₁ i ^ 2
    let B : ℤ := ∑ i : Fin d, v₁ i * v₂ i
    let C : ℤ := ∑ i : Fin d, v₂ i ^ 2
    let Δ : ℤ := A * C - B ^ 2
    have h11 : inner ℝ u₁ u₁ = (A : ℝ) := by simpa [A, sq] using inner_intToEuclidean d v₁ v₁
    have h12 : inner ℝ u₁ u₂ = (B : ℝ) := inner_intToEuclidean d v₁ v₂
    have h22 : inner ℝ u₂ u₂ = (C : ℝ) := by simpa [C, sq] using inner_intToEuclidean d v₂ v₂
    have hu₁_ne : u₁ ≠ 0 := hu₁_eq ▸ sub_ne_zero.mpr hp₀₁.symm
    have hu₂_ne : u₂ ≠ 0 := hu₂_eq ▸ sub_ne_zero.mpr hp₀₂.symm
    have hA_pos_real : (0 : ℝ) < (A : ℝ) :=
      (h11 ▸ real_inner_self_eq_norm_sq u₁).symm ▸ sq_pos_of_pos (norm_pos_iff.mpr hu₁_ne)
    have hA_pos : 1 ≤ A := Int.add_one_le_iff.mpr (by exact_mod_cast hA_pos_real)
    have hC_pos : 1 ≤ C := Int.add_one_le_iff.mpr (by
      exact_mod_cast ((h22 ▸ real_inner_self_eq_norm_sq u₂).symm ▸
        sq_pos_of_pos (norm_pos_iff.mpr hu₂_ne) : (0 : ℝ) < (C : ℝ)))
    let w₂ : EuclideanSpace ℝ (Fin d) := (A : ℝ) • u₂ - (B : ℝ) • u₁
    have hw₂_orth : inner ℝ u₁ w₂ = 0 := by
      simp only [w₂, inner_sub_right, real_inner_smul_right]; rw [h11, h12]; ring
    have hw₂_norm_sq : ‖w₂‖ ^ 2 = (A : ℝ) * (Δ : ℝ) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w₂, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm u₁ u₂, h11, h12, h22]; push_cast [Δ]; ring
    have hw₂_ne : w₂ ≠ 0 := by
      intro hw0
      have hu₂_in_span : u₂ ∈ Submodule.span ℝ ({u₁} : Set (EuclideanSpace ℝ (Fin d))) :=
        Submodule.mem_span_singleton.mpr ⟨(B : ℝ) / (A : ℝ), by
          rw [div_eq_inv_mul, ← smul_smul, ← sub_eq_zero.mp hw0, inv_smul_smul₀ hA_pos_real.ne']⟩
      have hle1 : W.direction ≤ Submodule.span ℝ ({u₁} : Set (EuclideanSpace ℝ (Fin d))) := by
        rw [← hspan_eq, Submodule.span_le]
        rintro u (rfl | rfl)
        · exact Submodule.mem_span_singleton_self u₁
        · exact hu₂_in_span
      have hfr1 := (Submodule.finrank_mono hle1).trans (finrank_span_singleton hu₁_ne).le
      omega
    have hΔ_pos_real : (0 : ℝ) < (Δ : ℝ) := by
      have hpos : 0 < (A : ℝ) * (Δ : ℝ) := hw₂_norm_sq ▸ sq_pos_of_pos (norm_pos_iff.mpr hw₂_ne)
      nlinarith
    have hΔ_pos : 1 ≤ Δ := Int.add_one_le_iff.mpr (by exact_mod_cast hΔ_pos_real)
    have h22_div : inner ℝ u₂ u₂ = ((Δ : ℝ) + (B : ℝ) ^ 2) / (A : ℝ) := by
      rw [h22]; field_simp [hA_pos_real.ne']; push_cast [Δ]; ring
    let c_rel : EuclideanSpace ℝ (Fin d) := c₀_pt - intToEuclidean d x₀
    have hc_W : c_rel ∈ W.direction := W.vsub_mem_direction hc₀W hp₀W
    have hc_u₁ : 2 * inner ℝ c_rel u₁ = (A : ℝ) := by
      rw [hu₁_eq, two_mul_inner_center_sub_eq_norm_sq hp₀_sph hp₁_sph,
        ← hu₁_eq, ← real_inner_self_eq_norm_sq, h11]
    have hc_u₂ : 2 * inner ℝ c_rel u₂ = (C : ℝ) := by
      rw [hu₂_eq, two_mul_inner_center_sub_eq_norm_sq hp₀_sph hp₂_sph,
        ← hu₂_eq, ← real_inner_self_eq_norm_sq, h22]
    have hc_w₂ : 2 * inner ℝ c_rel w₂ = (A : ℝ) * ((C : ℝ) - (B : ℝ)) := by
      simp only [w₂, inner_sub_right, real_inner_smul_right]
      linear_combination (A : ℝ) * hc_u₂ - (B : ℝ) * hc_u₁
    have hc_decomp : (2 * (A : ℝ) * (Δ : ℝ)) • c_rel =
        ((Δ : ℝ) * (A : ℝ)) • u₁ + ((A : ℝ) * ((C : ℝ) - (B : ℝ))) • w₂ := by
      have h := congr_arg ((2 : ℝ) • ·)
        (orthogonal_decomp_plane hA_pos_real.ne' h11 h12 h22_div (hmem_W_decomp c_rel hc_W))
      simp only [smul_add, smul_smul] at h
      rw [show 2 * ((A : ℝ) * (Δ : ℝ)) = 2 * (A : ℝ) * (Δ : ℝ) by ring,
        show 2 * ((Δ : ℝ) * inner ℝ c_rel u₁) = (Δ : ℝ) * (2 * inner ℝ c_rel u₁) by ring,
        hc_u₁, hc_w₂] at h
      exact h
    let X_S : Finset (Fin d → ℤ) :=
      @Finset.filter _ (fun x : Fin d → ℤ ↦ intToEuclidean d x ∈ S)
        (Classical.decPred _) (intGridCube d n)
    have hmem_XS : ∀ {x : Fin d → ℤ}, x ∈ X_S ↔ x ∈ intGridCube d n ∧ intToEuclidean d x ∈ S :=
      fun {x} ↦ @Finset.mem_filter _ (fun y : Fin d → ℤ ↦ intToEuclidean d y ∈ S)
        (Classical.decPred _) (intGridCube d n) x
    have hsl_eq_map : latticeCubeSlice d n S = X_S.map (intToEuclidean d) := by
      ext p
      simp only [mem_latticeCubeSlice, mem_latticeCube, Finset.mem_map, hmem_XS]
      constructor
      · rintro ⟨⟨x, hx, hxp⟩, hpS⟩; exact ⟨x, ⟨hx, hxp.symm ▸ hpS⟩, hxp⟩
      · rintro ⟨x, ⟨hx, hxS⟩, hxp⟩; exact ⟨⟨x, hx, hxp⟩, hxp ▸ hxS⟩
    let k₁ : (Fin d → ℤ) → ℤ := fun x ↦ ∑ i : Fin d, (x i - x₀ i) * v₁ i
    let k₂ : (Fin d → ℤ) → ℤ := fun x ↦ ∑ i : Fin d, (x i - x₀ i) * v₂ i
    let t_fn : (Fin d → ℤ) → ℤ := fun x ↦ A * k₂ x - B * k₁ x
    let u_fn : (Fin d → ℤ) → ℤ := fun x ↦ 2 * k₁ x - A
    let v_fn : (Fin d → ℤ) → ℤ := fun x ↦ 2 * t_fn x - A * (C - B)
    let φ : (Fin d → ℤ) → ℤ × ℤ := fun x ↦ (u_fn x, v_fn x)
    have hvec_formula : ∀ x ∈ X_S,
        (2 * (A : ℝ) * (Δ : ℝ)) • (intToEuclidean d x - c₀_pt) =
          ((Δ : ℝ) * (u_fn x : ℝ)) • u₁ + (v_fn x : ℝ) • w₂ := by
      intro x hx
      have hxW : intToEuclidean d x ∈ W := (hS_eq ▸ (hmem_XS.mp hx).2).1
      let z : Fin d → ℤ := x - x₀
      have hz_eq : intToEuclidean d z = intToEuclidean d x - intToEuclidean d x₀ :=
        intToEuclidean_sub d x x₀
      have hzW : intToEuclidean d z ∈ W.direction := hz_eq ▸ W.vsub_mem_direction hxW hp₀W
      have hzk₁ : inner ℝ (intToEuclidean d z) u₁ = (k₁ x : ℝ) := inner_intToEuclidean d z v₁
      have hzk₂ : inner ℝ (intToEuclidean d z) u₂ = (k₂ x : ℝ) := inner_intToEuclidean d z v₂
      have hzw₂ : inner ℝ (intToEuclidean d z) w₂ = (t_fn x : ℝ) := by
        simp only [w₂, t_fn, inner_sub_right, real_inner_smul_right]
        rw [hzk₁, hzk₂]; push_cast; ring
      have hz_decomp := congr_arg ((2 : ℝ) • ·)
        (orthogonal_decomp_plane hA_pos_real.ne' h11 h12 h22_div
          (hmem_W_decomp (intToEuclidean d z) hzW))
      simp only [smul_add, smul_smul] at hz_decomp
      rw [hzk₁, hzw₂, show 2 * ((A : ℝ) * (Δ : ℝ)) = 2 * (A : ℝ) * (Δ : ℝ) by ring] at hz_decomp
      have hdiff : intToEuclidean d x - c₀_pt = intToEuclidean d z - c_rel := by
        rw [hz_eq]; dsimp only [c_rel]; abel
      rw [hdiff, smul_sub, hz_decomp, hc_decomp]
      dsimp only [u_fn, v_fn]; push_cast; module
    have hφ_inj : Set.InjOn φ (X_S : Set (Fin d → ℤ)) := by
      intro x hx y hy hφeq
      have hu : u_fn x = u_fn y := congr_arg Prod.fst hφeq
      have hv : v_fn x = v_fn y := congr_arg Prod.snd hφeq
      have hsmul_eq : (2 * (A : ℝ) * (Δ : ℝ)) • (intToEuclidean d x - c₀_pt) =
          (2 * (A : ℝ) * (Δ : ℝ)) • (intToEuclidean d y - c₀_pt) := by
        rw [hvec_formula x hx, hvec_formula y hy, hu, hv]
      exact intToEuclidean_injective d (sub_left_inj.mp
        (smul_right_injective _ (by positivity : 2 * (A : ℝ) * (Δ : ℝ) ≠ 0) hsmul_eq))
    let M_Z : ℤ := A ^ 2 * (C - B) ^ 2 + Δ * A ^ 2
    have hM_bounds : 1 ≤ M_Z ∧ M_Z ≤ 5 * (d : ℤ) ^ 4 * (n : ℤ) ^ 8 :=
      int_gram_bounds hx₀ hx₁ hx₂ hA_pos hC_pos hΔ_pos
    have hx₀_XS : x₀ ∈ X_S := hmem_XS.mpr ⟨hx₀, by rw [hS_eq]; exact ⟨hp₀W, hp₀_sph⟩⟩
    have hquad_norm_eq : ∀ x ∈ X_S, v_fn x ^ 2 + Δ * u_fn x ^ 2 = M_Z := by
      have hnorm_rhs : ∀ x ∈ X_S,
          ((A : ℝ) * (Δ : ℝ)) * ((v_fn x : ℝ) ^ 2 + (Δ : ℝ) * (u_fn x : ℝ) ^ 2) =
            (2 * (A : ℝ) * (Δ : ℝ)) ^ 2 * r ^ 2 := by
        intro x hx
        have hx_sph : ‖intToEuclidean d x - c₀_pt‖ = r := by
          simpa [Metric.mem_sphere, dist_eq_norm] using (hS_eq ▸ (hmem_XS.mp hx).2).2
        have hlhs_norm : ‖(2 * (A : ℝ) * (Δ : ℝ)) • (intToEuclidean d x - c₀_pt)‖ ^ 2 =
            (2 * (A : ℝ) * (Δ : ℝ)) ^ 2 * r ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hx_sph]
        have horth_terms :
            inner ℝ (((Δ : ℝ) * (u_fn x : ℝ)) • u₁) ((v_fn x : ℝ) • w₂) = 0 := by
          rw [real_inner_smul_left, real_inner_smul_right, hw₂_orth, mul_zero, mul_zero]
        have hrhs_norm : ‖((Δ : ℝ) * (u_fn x : ℝ)) • u₁ + (v_fn x : ℝ) • w₂‖ ^ 2 =
            ((A : ℝ) * (Δ : ℝ)) * ((v_fn x : ℝ) ^ 2 + (Δ : ℝ) * (u_fn x : ℝ) ^ 2) := by
          rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_terms,
            ← sq, ← sq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            mul_pow, mul_pow, sq_abs, sq_abs, ← real_inner_self_eq_norm_sq u₁, h11,
            hw₂_norm_sq]
          ring
        rw [← hrhs_norm, ← hvec_formula x hx, hlhs_norm]
      intro x hx
      have heq_real : (v_fn x : ℝ) ^ 2 + (Δ : ℝ) * (u_fn x : ℝ) ^ 2 =
          (v_fn x₀ : ℝ) ^ 2 + (Δ : ℝ) * (u_fn x₀ : ℝ) ^ 2 :=
        mul_left_cancel₀ (by positivity : (A : ℝ) * (Δ : ℝ) ≠ 0)
          ((hnorm_rhs x hx).trans (hnorm_rhs x₀ hx₀_XS).symm)
      have heq_Z : v_fn x ^ 2 + Δ * u_fn x ^ 2 = v_fn x₀ ^ 2 + Δ * u_fn x₀ ^ 2 := by
        exact_mod_cast heq_real
      have hu_x₀ : u_fn x₀ = -A := by simp [u_fn, k₁]
      have hv_x₀ : v_fn x₀ = -A * (C - B) := by simp [v_fn, t_fn, k₁, k₂]
      rw [heq_Z, hu_x₀, hv_x₀]; dsimp only [M_Z]; ring
    let D_nat : ℕ := Δ.toNat
    let M_nat : ℕ := M_Z.toNat
    have hD_cast : (D_nat : ℤ) = Δ := Int.toNat_of_nonneg (by omega)
    have hM_cast : (M_nat : ℤ) = M_Z := Int.toNat_of_nonneg (by linarith [hM_bounds.1])
    have hD_nat_pos : 1 ≤ D_nat := by omega
    have hM_nat_pos : 1 ≤ M_nat := by exact_mod_cast (hM_cast.symm ▸ hM_bounds.1 : (1 : ℤ) ≤ _)
    have hM_nat_upper : M_nat ≤ 5 * d ^ 4 * n ^ 8 := by
      have : (M_nat : ℤ) ≤ ((5 * d ^ 4 * n ^ 8 : ℕ) : ℤ) := by rw [hM_cast]; simpa using hM_bounds.2
      exact_mod_cast this
    have hφ_maps : ∀ x ∈ X_S, φ x ∈ quadNormSolutions D_nat M_nat := fun x hx ↦ by
      rw [mem_quadNormSolutions_iff hD_nat_pos, hD_cast, hM_cast]
      exact hquad_norm_eq x hx
    calc
      (#(latticeCubeSlice d n S) : ℝ) = (#X_S : ℝ) := by rw [hsl_eq_map, Finset.card_map]
      _ ≤ (#(quadNormSolutions D_nat M_nat) : ℝ) := by
        exact_mod_cast Finset.card_le_card_of_injOn φ hφ_maps hφ_inj
      _ ≤ (n : ℝ) ^ (c₀ / Real.logb 2 (Real.logb 2 (n : ℝ))) :=
        hc₀_bound hn hD_nat_pos hM_nat_pos hM_nat_upper
      _ ≤ (n : ℝ) ^ (c / Real.logb 2 (Real.logb 2 (n : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
          (div_le_div_of_nonneg_right (le_max_right 2 c₀) hlogb_pos.le)

/-! ### 3. General $k$-Sphere Lattice-Point Bound via Coordinate Slicing -/

private lemma isKSphere_latticeCube_bound_of_base {d : ℕ} {c : ℝ} (hc_pos : 0 < c)
    (hbase : ∀ {n : ℕ}, 3 ≤ n → ∀ {S : Set (EuclideanSpace ℝ (Fin d))}, IsKSphere d 1 S →
      (#(latticeCubeSlice d n S) : ℝ) ≤ (n : ℝ) ^ (c / Real.logb 2 (Real.logb 2 (n : ℝ)))) :
    ∀ (m : ℕ) {n : ℕ}, 3 ≤ n → ∀ {S : Set (EuclideanSpace ℝ (Fin d))}, IsKSphere d (m + 1) S →
      (#(latticeCubeSlice d n S) : ℝ) ≤
        (n : ℝ) ^ ((m : ℝ) + c / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
  intro m
  induction m with
  | zero => exact fun {_} hn {_} hS ↦ by simpa using hbase hn hS
  | succ m ih =>
    intro n hn S hS
    obtain ⟨hlogb_pos, _⟩ := logb_two_logb_two_pos_and_ratio_ge_one hn
    obtain ⟨i, hi_dich⟩ := exists_coord_slice_isKSphere_dichotomy (by omega : 1 ≤ m + 2) hS
    let sliceSet : ℤ → Set (EuclideanSpace ℝ (Fin d)) :=
      fun t ↦ S ∩ {x : EuclideanSpace ℝ (Fin d) | x.ofLp i = (t : ℝ)}
    have hcov : latticeCubeSlice d n S ⊆
        (Finset.Icc (1 : ℤ) (n : ℤ)).biUnion (fun t ↦ latticeCubeSlice d n (sliceSet t)) := by
      intro p hp
      obtain ⟨hp_cube, hpS⟩ := mem_latticeCubeSlice.mp hp
      obtain ⟨x, hx, rfl⟩ := mem_latticeCube.mp hp_cube
      exact Finset.mem_biUnion.mpr ⟨x i, Finset.mem_Icc.mpr (mem_intGridCube.mp hx i),
        mem_latticeCubeSlice.mpr ⟨hp_cube, ⟨hpS, by simp [intToEuclidean_ofLp]⟩⟩⟩
    set E : ℝ := (m : ℝ) + c / Real.logb 2 (Real.logb 2 (n : ℝ))
    have hE_nonneg : 0 ≤ E := by dsimp only [E]; positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hone_le_rpow : (1 : ℝ) ≤ (n : ℝ) ^ E :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hE_nonneg
    have hslice_bound : ∀ t ∈ Finset.Icc (1 : ℤ) (n : ℤ),
        (#(latticeCubeSlice d n (sliceSet t)) : ℝ) ≤ (n : ℝ) ^ E := fun t _ ↦ by
      rcases hi_dich (t : ℝ) with hemp | ⟨p, hsing⟩ | hksph
      · have h0 : sliceSet t = ∅ := hemp
        rw [h0, latticeCubeSlice_empty]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
      · have h1 : sliceSet t = {p} := hsing
        have hle1 : (#(latticeCubeSlice d n (sliceSet t)) : ℝ) ≤ 1 := by
          rw [h1]; exact_mod_cast card_latticeCubeSlice_singleton_le d n p
        exact hle1.trans hone_le_rpow
      · exact ih hn hksph
    have hcard_nat : #(latticeCubeSlice d n S) ≤
        ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), #(latticeCubeSlice d n (sliceSet t)) :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hIcc_card : #(Finset.Icc (1 : ℤ) (n : ℤ)) = n := by rw [Int.card_Icc]; omega
    calc
      (#(latticeCubeSlice d n S) : ℝ)
          ≤ ∑ t ∈ Finset.Icc (1 : ℤ) (n : ℤ), (#(latticeCubeSlice d n (sliceSet t)) : ℝ) := by
        exact_mod_cast hcard_nat
      _ ≤ ∑ _ ∈ Finset.Icc (1 : ℤ) (n : ℤ), (n : ℝ) ^ E := Finset.sum_le_sum hslice_bound
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ E := by
        rw [Finset.sum_const, hIcc_card, nsmul_eq_mul, Real.rpow_one]
      _ = (n : ℝ) ^ (((m + 1 : ℕ) : ℝ) + c / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
        rw [← Real.rpow_add hn_pos 1 E]; congr 1; dsimp only [E]; push_cast; ring

/-- For every ambient dimension $d \ge 2$, there exists a constant $c > 0$ depending only on $d$
such that for every $1 \le k \le d - 1$, every $n \ge 3$, and every $k$-sphere
$S \subseteq \mathbb{R}^d$, the lattice slice $[n]^d \cap S$ has cardinality at most
$n^{k - 1 + c / \log_2 \log_2 n}$. -/
theorem exists_isKSphere_latticeCube_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ c > (0 : ℝ), ∀ {k n : ℕ}, 1 ≤ k → k ≤ d - 1 → 3 ≤ n →
      ∀ {S : Set (EuclideanSpace ℝ (Fin d))}, IsKSphere d k S →
        (#(latticeCubeSlice d n S) : ℝ) ≤
          (n : ℝ) ^ ((k : ℝ) - 1 + c / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
  obtain ⟨c, hc_ge2, hc_base⟩ := exists_isKSphere_one_latticeCube_bound hd
  have hc_pos : 0 < c := by linarith
  refine ⟨c, hc_pos, fun {k n} hk1 _ hn {S} hS ↦ ?_⟩
  have hk_eq : (k - 1) + 1 = k := by omega
  have hbound := isKSphere_latticeCube_bound_of_base hc_pos hc_base (k - 1) hn (hk_eq ▸ hS)
  rwa [Nat.cast_sub hk1, Nat.cast_one] at hbound

/-! ### 4. Circumscribed $k$-Sphere Uniqueness and Finite Spherical Trace Covers -/

/-- Any $k + 2$ affinely independent points in `EuclideanSpace ℝ (Fin d)` lie on at most one
$k$-sphere. -/
theorem eq_of_isKSphere_of_affineIndependent {d k : ℕ}
    {B : Finset (EuclideanSpace ℝ (Fin d))} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hcard : #B = k + 2) (haff : AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin d)))
    (h₁ : IsKSphere d k S₁) (h₂ : IsKSphere d k S₂)
    (hBS₁ : (B : Set (EuclideanSpace ℝ (Fin d))) ⊆ S₁)
    (hBS₂ : (B : Set (EuclideanSpace ℝ (Fin d))) ⊆ S₂) :
    S₁ = S₂ := by
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < #B)
  obtain ⟨W₁, c₁, r₁, hc₁W₁, hdim₁, _, rfl⟩ := isKSphere_iff.mp h₁
  obtain ⟨W₂, c₂, r₂, hc₂W₂, hdim₂, _, rfl⟩ := isKSphere_iff.mp h₂
  have hfr_B : Module.finrank ℝ (vectorSpan ℝ (B : Set (EuclideanSpace ℝ (Fin d)))) = k + 1 := by
    have hset : Set.range ((↑) : B → EuclideanSpace ℝ (Fin d)) =
        (B : Set (EuclideanSpace ℝ (Fin d))) := by ext x; simp
    rw [← hset]; exact haff.finrank_vectorSpan (n := k + 1) (by simpa using hcard)
  have hBW₁ : (B : Set (EuclideanSpace ℝ (Fin d))) ⊆ (W₁ : Set _) := fun x hx ↦ (hBS₁ hx).1
  have hBW₂ : (B : Set (EuclideanSpace ℝ (Fin d))) ⊆ (W₂ : Set _) := fun x hx ↦ (hBS₂ hx).1
  have hdir₁ : vectorSpan ℝ (B : Set (EuclideanSpace ℝ (Fin d))) = W₁.direction := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [← direction_affineSpan]; exact AffineSubspace.direction_le (affineSpan_le.mpr hBW₁)
    · rw [hfr_B, hdim₁]
  have hdir₂ : vectorSpan ℝ (B : Set (EuclideanSpace ℝ (Fin d))) = W₂.direction := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [← direction_affineSpan]; exact AffineSubspace.direction_le (affineSpan_le.mpr hBW₂)
    · rw [hfr_B, hdim₂]
  have hW_eq : W₁ = W₂ := by
    ext x
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (hBW₁ hb₀),
      ← AffineSubspace.vsub_right_mem_direction_iff_mem (hBW₂ hb₀), ← hdir₁, ← hdir₂]
  subst hW_eq
  have hcc_mem : c₂ - c₁ ∈ vectorSpan ℝ (B : Set (EuclideanSpace ℝ (Fin d))) :=
    hdir₁.symm ▸ W₁.vsub_mem_direction hc₂W₂ hc₁W₁
  let s₁ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d)) := ⟨c₁, r₁⟩
  let s₂ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin d)) := ⟨c₂, r₂⟩
  have horth : vectorSpan ℝ (B : Set (EuclideanSpace ℝ (Fin d))) ≤
      (Submodule.span ℝ ({c₂ - c₁} : Set (EuclideanSpace ℝ (Fin d))))ᗮ := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (Finset.mem_coe.mpr hb₀), Submodule.span_le]
    rintro v ⟨b, hb, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hb₁ : b ∈ s₁ := (hBS₁ hb).2
    have hb₀₁ : b₀ ∈ s₁ := (hBS₁ hb₀).2
    have hb₂ : b ∈ s₂ := (hBS₂ hb).2
    have hb₀₂ : b₀ ∈ s₂ := (hBS₂ hb₀).2
    simpa [s₁, s₂, real_inner_comm] using
      EuclideanGeometry.inner_vsub_vsub_of_mem_sphere_of_mem_sphere hb₀₁ hb₁ hb₀₂ hb₂
  have hcc_zero : c₁ = c₂ := by
    have h0 := horth hcc_mem
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_self_eq_zero, sub_eq_zero] at h0
    exact h0.symm
  subst hcc_zero
  have hr_eq : r₁ = r₂ := ((hBS₁ hb₀).2 : dist b₀ c₁ = r₁).symm.trans (hBS₂ hb₀).2
  rw [hr_eq]

private lemma choose_le_pow (N m : ℕ) : N.choose m ≤ N ^ m := by
  induction N generalizing m with
  | zero => cases m <;> simp
  | succ N ih =>
    cases m with
    | zero => simp
    | succ m =>
      calc
        (N + 1).choose (m + 1) = N.choose m + N.choose (m + 1) := Nat.choose_succ_succ N m
        _ ≤ N ^ m + N ^ (m + 1) := Nat.add_le_add (ih m) (ih (m + 1))
        _ = N ^ m * (N + 1) := by ring
        _ ≤ (N + 1) ^ m * (N + 1) :=
          Nat.mul_le_mul_right (N + 1) (Nat.pow_le_pow_left (Nat.le_succ N) m)
        _ = (N + 1) ^ (m + 1) := (pow_succ (N + 1) m).symm

private lemma exists_finset_affineBasis {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q₀ : Finset V) :
    ∃ B ⊆ Q₀, affineSpan ℝ (B : Set V) = affineSpan ℝ (Q₀ : Set V) ∧
      AffineIndependent ℝ ((↑) : B → V) := by
  classical
  obtain ⟨t, hts, hspan_t, haff_t⟩ := exists_affineIndependent ℝ V (Q₀ : Set V)
  let B : Finset V := Q₀.filter (· ∈ t)
  have hBt : ∀ x, x ∈ B ↔ x ∈ t := fun x ↦
    ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨hts h, h⟩⟩
  have hcoe : (B : Set V) = t := Set.ext hBt
  let e : B ↪ t := ⟨fun x ↦ ⟨x.1, (hBt x.1).mp x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have he : ((↑) : t → V) ∘ e = ((↑) : B → V) := rfl
  exact ⟨B, Finset.filter_subset _ Q₀, hcoe.symm ▸ hspan_t, he ▸ haff_t.comp_embedding e⟩

/-- For every ambient dimension $d \ge 3$, there exists a constant $c > 0$ such that for every
$n \in \mathbb{N}$, there is a finite collection $\mathcal{C}$ of at most $d n^{d^2}$ subsets of
$[n]^d$, each of size at most $n^{d - 3 + c / \log_2 \log_2 n}$ when $n \ge 3$, covering every
$(d - 2)$-sphere slice $[n]^d \cap S$ of cardinality at least $3$. -/
theorem exists_isKSphere_sub_two_cover {d : ℕ} (hd : 3 ≤ d) :
    ∃ c > (0 : ℝ), ∀ n : ℕ,
      ∃ 𝒞 : Finset (Finset (EuclideanSpace ℝ (Fin d))),
        #𝒞 ≤ d * n ^ (d ^ 2) ∧
        (∀ Q ∈ 𝒞, Q ⊆ latticeCube d n ∧
          (3 ≤ n → (#Q : ℝ) ≤
            (n : ℝ) ^ ((d : ℝ) - 3 + c / Real.logb 2 (Real.logb 2 (n : ℝ))))) ∧
        ∀ S : Set (EuclideanSpace ℝ (Fin d)), IsKSphere d (d - 2) S →
          #(latticeCubeSlice d n S) ≤ 2 ∨ ∃ Q ∈ 𝒞, latticeCubeSlice d n S ⊆ Q := by
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_isKSphere_latticeCube_bound (by omega : 2 ≤ d)
  refine ⟨c, hc_pos, fun n ↦ ?_⟩
  classical
  let ℬ_all : Finset (Finset (EuclideanSpace ℝ (Fin d))) :=
    (Finset.Icc 3 d).biUnion fun m ↦ (latticeCube d n).powersetCard m
  let validPred : Finset (EuclideanSpace ℝ (Fin d)) → Prop := fun B ↦
    AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin d)) ∧
      ∃ S' : Set (EuclideanSpace ℝ (Fin d)),
        IsKSphere d (#B - 2) S' ∧ (B : Set (EuclideanSpace ℝ (Fin d))) ⊆ S'
  let ℬ : Finset (Finset (EuclideanSpace ℝ (Fin d))) := ℬ_all.filter validPred
  let sliceOf : {B // B ∈ ℬ} → Finset (EuclideanSpace ℝ (Fin d)) := fun b ↦
    latticeCubeSlice d n (Classical.choose ((Finset.mem_filter.mp b.2).2.2))
  let 𝒞 : Finset (Finset (EuclideanSpace ℝ (Fin d))) := ℬ.attach.image sliceOf
  have hcard_ℬ_all : #ℬ_all ≤ d * n ^ (d ^ 2) := by
    have hpow_le : ∀ m ∈ Finset.Icc 3 d, (n ^ d) ^ m ≤ n ^ (d ^ 2) := fun m hm ↦ by
      obtain ⟨hm3, hmd⟩ := Finset.mem_Icc.mp hm
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [zero_pow (by omega : d ≠ 0), zero_pow (by omega : m ≠ 0),
          zero_pow (pow_ne_zero 2 (by omega : d ≠ 0))]
      · exact (Nat.pow_le_pow_right (Nat.one_le_pow d n (Nat.pos_of_ne_zero hn0)) hmd).trans_eq
          (by rw [← pow_mul, sq])
    calc
      #ℬ_all ≤ ∑ m ∈ Finset.Icc 3 d, #((latticeCube d n).powersetCard m) := Finset.card_biUnion_le
      _ = ∑ m ∈ Finset.Icc 3 d, (n ^ d).choose m := by simp [card_latticeCube]
      _ ≤ ∑ m ∈ Finset.Icc 3 d, (n ^ d) ^ m := Finset.sum_le_sum fun m _ ↦ choose_le_pow (n ^ d) m
      _ ≤ ∑ _ ∈ Finset.Icc 3 d, n ^ (d ^ 2) := Finset.sum_le_sum hpow_le
      _ = #(Finset.Icc 3 d) * n ^ (d ^ 2) := by simp
      _ ≤ d * n ^ (d ^ 2) := by rw [Nat.card_Icc]; exact Nat.mul_le_mul_right _ (by omega)
  have hcard_𝒞 : #𝒞 ≤ d * n ^ (d ^ 2) :=
    Finset.card_image_le.trans
      ((Finset.card_attach (s := ℬ)).le.trans ((Finset.card_filter_le _ _).trans hcard_ℬ_all))
  refine ⟨𝒞, hcard_𝒞, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨hb_all, _, hexS'⟩ := Finset.mem_filter.mp b.2
    obtain ⟨m, hm_Icc, hb_pow⟩ := Finset.mem_biUnion.mp hb_all
    obtain ⟨hm3, hmd⟩ := Finset.mem_Icc.mp hm_Icc
    have hcard_b : #b.1 = m := (Finset.mem_powersetCard.mp hb_pow).2
    let S' := Classical.choose hexS'
    have hS'_spec : IsKSphere d (#b.1 - 2) S' ∧ (b.1 : Set _) ⊆ S' := Classical.choose_spec hexS'
    refine ⟨latticeCubeSlice_subset_latticeCube d n S', fun hn3 ↦ ?_⟩
    have hbound := hc_bound (by omega : 1 ≤ #b.1 - 2) (by omega : #b.1 - 2 ≤ d - 1) hn3 hS'_spec.1
    refine hbound.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) ?_)
    have hcast1 : ((#b.1 - 2 : ℕ) : ℝ) ≤ ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : _ ≤ _)
    have hcast2 : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ d)]; norm_num
    linarith
  · intro S hS
    by_cases hle2 : #(latticeCubeSlice d n S) ≤ 2
    · exact Or.inl hle2
    · right
      push Not at hle2
      set Q₀ := latticeCubeSlice d n S
      obtain ⟨W, c₀, r, _, hdimW, hr, hS_eq⟩ := isKSphere_iff.mp hS
      have hQ₀_sub_S : (Q₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆ S :=
        coe_latticeCubeSlice_subset d n S
      have hQ₀_sub_W : (Q₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆ (W : Set _) :=
        fun x hx ↦ (hS_eq ▸ hQ₀_sub_S hx).1
      have hQ₀_sub_sph : (Q₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere c₀ r :=
        fun x hx ↦ (hS_eq ▸ hQ₀_sub_S hx).2
      have hSph : IsSphere d (Metric.sphere c₀ r) := isSphere_iff.mpr ⟨c₀, r, hr, rfl⟩
      let W' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
        affineSpan ℝ (Q₀ : Set (EuclideanSpace ℝ (Fin d)))
      obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < #Q₀)
      have hW'_ne : (W' : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
        ⟨q₀, subset_affineSpan ℝ _ hq₀⟩
      have hfr_le : Module.finrank ℝ W'.direction ≤ d - 1 := by
        have hle := Submodule.finrank_mono
          (AffineSubspace.direction_le (affineSpan_le.mpr hQ₀_sub_W))
        change Module.finrank ℝ W'.direction ≤ Module.finrank ℝ W.direction at hle
        omega
      have hfr_ge2 : 2 ≤ Module.finrank ℝ W'.direction := by
        by_contra hlt2
        have hcol : Collinear ℝ (Q₀ : Set (EuclideanSpace ℝ (Fin d))) := by
          rw [collinear_iff_finrank_le_one, ← direction_affineSpan]
          change Module.finrank ℝ W'.direction ≤ 1; omega
        have := card_le_two_of_collinear_of_subset_isSphere hSph hQ₀_sub_sph hcol
        omega
      let k' : ℕ := Module.finrank ℝ W'.direction - 1
      have hk'_dim : Module.finrank ℝ W'.direction = k' + 1 := by omega
      let S' : Set (EuclideanSpace ℝ (Fin d)) :=
        (W' : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.sphere c₀ r
      have hQ₀_sub_S' : (Q₀ : Set (EuclideanSpace ℝ (Fin d))) ⊆ S' :=
        fun x hx ↦ ⟨subset_affineSpan ℝ _ hx, hQ₀_sub_sph hx⟩
      have hS'_ksph : IsKSphere d k' S' := by
        rcases affineSubspace_inter_isSphere_dichotomy hW'_ne hk'_dim hSph with
          hemp | ⟨p, hsing⟩ | hksph
        · exfalso
          have hmem : q₀ ∈ (W' : Set _) ∩ Metric.sphere c₀ r := hQ₀_sub_S' hq₀
          rw [hemp] at hmem; exact hmem
        · exfalso
          obtain ⟨q₁, hq₁, q₂, hq₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < #Q₀)
          have hm1 : q₁ ∈ ({p} : Set (EuclideanSpace ℝ (Fin d))) := hsing ▸ hQ₀_sub_S' hq₁
          have hm2 : q₂ ∈ ({p} : Set (EuclideanSpace ℝ (Fin d))) := hsing ▸ hQ₀_sub_S' hq₂
          exact hne12 (hm1.trans hm2.symm)
        · exact hksph
      obtain ⟨B, hB_sub_Q₀, hspan_B, hB_aff⟩ := exists_finset_affineBasis Q₀
      have hB_sub_cube : B ⊆ latticeCube d n :=
        hB_sub_Q₀.trans (latticeCubeSlice_subset_latticeCube d n S)
      have hfr_B : Module.finrank ℝ (vectorSpan ℝ (B : Set (EuclideanSpace ℝ (Fin d)))) =
          k' + 1 := by
        rw [← direction_affineSpan, hspan_B]; exact hk'_dim
      have hB_ne : B.Nonempty := by
        by_contra hemp_B
        rw [Finset.not_nonempty_iff_eq_empty] at hemp_B
        have hle_bot : affineSpan ℝ (B : Set (EuclideanSpace ℝ (Fin d))) ≤ ⊥ :=
          affineSpan_le.mpr (by simp [hemp_B])
        have hbot_mem : q₀ ∈ (⊥ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :=
          hle_bot (hspan_B.symm ▸ subset_affineSpan ℝ _ hq₀)
        exact Set.notMem_empty q₀ hbot_mem
      have hB_card : #B = k' + 2 := by
        have hpos_B : 1 ≤ #B := Finset.card_pos.mpr hB_ne
        have hset : Set.range ((↑) : B → EuclideanSpace ℝ (Fin d)) =
            (B : Set (EuclideanSpace ℝ (Fin d))) := by ext x; simp
        have hfr_aff := hB_aff.finrank_vectorSpan (n := #B - 1) (by simp; omega)
        rw [hset, hfr_B] at hfr_aff; omega
      have hB_mem_all : B ∈ ℬ_all := Finset.mem_biUnion.mpr
        ⟨#B, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_powersetCard.mpr ⟨hB_sub_cube, rfl⟩⟩
      have hk'_eq : #B - 2 = k' := by omega
      have hB_sub_S' : (B : Set (EuclideanSpace ℝ (Fin d))) ⊆ S' :=
        (Finset.coe_subset.mpr hB_sub_Q₀).trans hQ₀_sub_S'
      have hB_mem : B ∈ ℬ :=
        Finset.mem_filter.mpr ⟨hB_mem_all, ⟨hB_aff, ⟨S', hk'_eq ▸ hS'_ksph, hB_sub_S'⟩⟩⟩
      let b : {X // X ∈ ℬ} := ⟨B, hB_mem⟩
      let S'_chosen := Classical.choose ((Finset.mem_filter.mp b.2).2.2)
      have hchosen_spec := Classical.choose_spec ((Finset.mem_filter.mp b.2).2.2)
      have hS'_eq : S'_chosen = S' :=
        eq_of_isKSphere_of_affineIndependent (by omega : #B = (#B - 2) + 2) hB_aff
          hchosen_spec.1 (hk'_eq ▸ hS'_ksph) hchosen_spec.2 hB_sub_S'
      refine ⟨sliceOf b, Finset.mem_image.mpr ⟨b, Finset.mem_attach _ b, rfl⟩, ?_⟩
      change Q₀ ⊆ latticeCubeSlice d n S'_chosen
      rw [hS'_eq]
      exact fun x hx ↦ mem_latticeCubeSlice.mpr ⟨(mem_latticeCubeSlice.mp hx).1, hQ₀_sub_S' hx⟩

/-- For every ambient dimension $d \ge 2$, there exists a constant $c > 0$ such that for every
$n \in \mathbb{N}$, there is a finite collection $\mathcal{C}'$ of at most $n^{d(d+1)}$ subsets of
$[n]^d$, each of size at most $n^{d - 2 + c / \log_2 \log_2 n}$ when $n \ge 3$, containing
`latticeCubeSlice d n S` for every sphere $S \subseteq \mathbb{R}^d$ that contains $d + 1$
affinely independent points of $[n]^d$. -/
theorem exists_genPos_isSphere_cover {d : ℕ} (hd : 2 ≤ d) :
    ∃ c > (0 : ℝ), ∀ n : ℕ,
      ∃ 𝒞' : Finset (Finset (EuclideanSpace ℝ (Fin d))),
        #𝒞' ≤ n ^ (d * (d + 1)) ∧
        (∀ Q ∈ 𝒞', Q ⊆ latticeCube d n ∧
          (3 ≤ n → (#Q : ℝ) ≤
            (n : ℝ) ^ ((d : ℝ) - 2 + c / Real.logb 2 (Real.logb 2 (n : ℝ))))) ∧
        ∀ S : Set (EuclideanSpace ℝ (Fin d)), IsSphere d S →
          ∀ T : Finset (EuclideanSpace ℝ (Fin d)),
            T ⊆ latticeCubeSlice d n S → #T = d + 1 →
            AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)) →
            latticeCubeSlice d n S ∈ 𝒞' := by
  obtain ⟨c, hc_pos, hc_bound⟩ := exists_isKSphere_latticeCube_bound hd
  refine ⟨c, hc_pos, fun n ↦ ?_⟩
  classical
  let validSpherePred : Finset (EuclideanSpace ℝ (Fin d)) → Prop := fun T ↦
    AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)) ∧
      ∃ S : Set (EuclideanSpace ℝ (Fin d)),
        IsSphere d S ∧ (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S
  let 𝒯 : Finset (Finset (EuclideanSpace ℝ (Fin d))) :=
    ((latticeCube d n).powersetCard (d + 1)).filter validSpherePred
  let sphereSliceOf : {T // T ∈ 𝒯} → Finset (EuclideanSpace ℝ (Fin d)) := fun t ↦
    latticeCubeSlice d n (Classical.choose ((Finset.mem_filter.mp t.2).2.2))
  let 𝒞' : Finset (Finset (EuclideanSpace ℝ (Fin d))) := 𝒯.attach.image sphereSliceOf
  have hcard_𝒞' : #𝒞' ≤ n ^ (d * (d + 1)) := by
    calc
      #𝒞' ≤ #𝒯.attach := Finset.card_image_le
      _ = #𝒯 := Finset.card_attach
      _ ≤ #((latticeCube d n).powersetCard (d + 1)) := Finset.card_filter_le _ _
      _ = (n ^ d).choose (d + 1) := by simp [card_latticeCube]
      _ ≤ (n ^ d) ^ (d + 1) := choose_le_pow (n ^ d) (d + 1)
      _ = n ^ (d * (d + 1)) := (pow_mul n d (d + 1)).symm
  refine ⟨𝒞', hcard_𝒞', ?_, ?_⟩
  · intro Q hQ
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hQ
    obtain ⟨_, _, hexS⟩ := Finset.mem_filter.mp t.2
    let S₀ := Classical.choose hexS
    have hS₀_spec : IsSphere d S₀ ∧ (t.1 : Set _) ⊆ S₀ := Classical.choose_spec hexS
    refine ⟨latticeCubeSlice_subset_latticeCube d n S₀, fun hn3 ↦ ?_⟩
    have hksph : IsKSphere d (d - 1) S₀ :=
      (isKSphere_pred_iff_isSphere (by omega : 1 ≤ d)).mpr hS₀_spec.1
    have hbound := hc_bound (by omega : 1 ≤ d - 1) le_rfl hn3 hksph
    have hcast : ((d - 1 : ℕ) : ℝ) - 1 = (d : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d)]; ring
    rwa [hcast] at hbound
  · intro S hS T hT_sub hT_card hT_aff
    have hT_cube : T ⊆ latticeCube d n :=
      hT_sub.trans (latticeCubeSlice_subset_latticeCube d n S)
    have hT_S : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S :=
      (Finset.coe_subset.mpr hT_sub).trans (coe_latticeCubeSlice_subset d n S)
    have hT_mem : T ∈ 𝒯 := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hT_cube, hT_card⟩, ⟨hT_aff, ⟨S, hS, hT_S⟩⟩⟩
    let t : {X // X ∈ 𝒯} := ⟨T, hT_mem⟩
    let S₀ := Classical.choose ((Finset.mem_filter.mp t.2).2.2)
    have hS₀_spec := Classical.choose_spec ((Finset.mem_filter.mp t.2).2.2)
    have hS_eq : S₀ = S :=
      eq_of_isSphere_of_affineIndependent hT_card hT_aff hS₀_spec.1 hS hS₀_spec.2 hT_S
    have hmem : sphereSliceOf t ∈ 𝒞' := Finset.mem_image.mpr ⟨t, Finset.mem_attach _ t, rfl⟩
    simpa only [sphereSliceOf, S₀, hS_eq] using hmem

/-! ### 5. Boundary Sharpness at $k = 0$: Counterexample for $0$-Spheres -/

/-- For every ambient dimension $d \ge 2$ and every positive constant $c > 0$, there exists a
threshold $N_0 \ge 3$ such that for all $n \ge N_0$, there is a $0$-sphere $S \subseteq
\mathbb{R}^d$ (`0 ≤ d - 1`) with $|[n]^d \cap S| = 2$ violating the bound
$n^{0 - 1 + c / \log_2 \log_2 n}$. -/
theorem not_isKSphere_zero_latticeCube_bound {d : ℕ} (hd : 2 ≤ d) (c : ℝ) (hc : 0 < c) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ S : Set (EuclideanSpace ℝ (Fin d)),
        IsKSphere d 0 S ∧ 0 ≤ d - 1 ∧ #(latticeCubeSlice d n S) = 2 ∧
          ¬ ((#(latticeCubeSlice d n S) : ℝ) ≤
              (n : ℝ) ^ ((0 : ℝ) - 1 + c / Real.logb 2 (Real.logb 2 (n : ℝ)))) := by
  let m : ℕ := Nat.ceil c
  have hm_pos : 1 ≤ m := Nat.one_le_ceil_iff.mpr hc
  let N₀ : ℕ := 2 ^ (2 ^ m)
  have h2m_ge2 : 2 ≤ 2 ^ m :=
    (pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hm_pos)
  have hN₀_ge4 : 4 ≤ N₀ :=
    (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide : 0 < 2) h2m_ge2)
  refine ⟨N₀, by omega, fun n hn ↦ ?_⟩
  let p₁ : EuclideanSpace ℝ (Fin d) := intToEuclidean d (fun _ : Fin d ↦ (1 : ℤ))
  let p₂ : EuclideanSpace ℝ (Fin d) := intToEuclidean d (fun _ : Fin d ↦ (2 : ℤ))
  have hp₁₂ : p₁ ≠ p₂ := fun heq ↦ by
    have hi := congr_fun (intToEuclidean_injective d heq) ⟨0, by omega⟩; omega
  let S : Set (EuclideanSpace ℝ (Fin d)) := {p₁, p₂}
  have hS0 : IsKSphere d 0 S := isKSphere_zero_iff_exists_pair.mpr ⟨p₁, p₂, hp₁₂, rfl⟩
  have hp₁_cube : p₁ ∈ latticeCube d n := intToEuclidean_mem_latticeCube.mpr
    (mem_intGridCube.mpr fun _ ↦ ⟨le_rfl, by exact_mod_cast (by omega : 1 ≤ n)⟩)
  have hp₂_cube : p₂ ∈ latticeCube d n := intToEuclidean_mem_latticeCube.mpr
    (mem_intGridCube.mpr fun _ ↦ ⟨by omega, by exact_mod_cast (by omega : 2 ≤ n)⟩)
  have hsl_eq : latticeCubeSlice d n S = ({p₁, p₂} : Finset (EuclideanSpace ℝ (Fin d))) := by
    ext x
    simp only [S, mem_latticeCubeSlice, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ h.2, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨hp₁_cube, Or.inl rfl⟩
    · exact ⟨hp₂_cube, Or.inr rfl⟩
  have hcard2 : #(latticeCubeSlice d n S) = 2 := by rw [hsl_eq, Finset.card_pair hp₁₂]
  refine ⟨S, hS0, Nat.zero_le _, hcard2, ?_⟩
  have hn_ge_pow : (2 : ℝ) ^ (2 ^ m : ℕ) ≤ (n : ℝ) := by
    simpa [N₀] using (by exact_mod_cast hn : (N₀ : ℝ) ≤ (n : ℝ))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogb_pow : ∀ k : ℕ, Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := fun k ↦ by
    rw [Real.logb, Real.log_pow, mul_div_cancel_right₀ _ hlog2_pos.ne']
  have hlogb1_ge : ((2 ^ m : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [← hlogb_pow (2 ^ m), Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hn_ge_pow) hlog2_pos.le
  have hlogb2_ge : (m : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    have hpow_m_eq : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
    rw [← hlogb_pow m, Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (by positivity) (hpow_m_eq ▸ hlogb1_ge)) hlog2_pos.le
  have hc_le_logb2 : c ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := (Nat.le_ceil c).trans hlogb2_ge
  have hexp_nonpos : (0 : ℝ) - 1 + c / Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ 0 := by
    linarith [(div_le_one (lt_of_lt_of_le hc hc_le_logb2)).mpr hc_le_logb2]
  have hrpow_le1 : (n : ℝ) ^ ((0 : ℝ) - 1 + c / Real.logb 2 (Real.logb 2 (n : ℝ))) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
      hexp_nonpos).trans_eq (Real.rpow_zero _)
  rw [hcard2]; norm_num; linarith

end Papers.arxiv_2412_02866
