module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kuniyasu Misu, "A game-theoretic approach
   to the asymptotic behavior of solutions to an obstacle problem for the mean curvature flow
   equation", arXiv:2403.00358, https://arxiv.org/abs/2403.00358. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00358.Defs

import Papers.arxiv_2403_00358.ExitTimes
import Papers.arxiv_2403_00358.GameInitialAndConvergence
import Papers.arxiv_2403_00358.MovingCircles
import Papers.arxiv_2403_00358.PacmanGame
import Papers.arxiv_2403_00358.SignedDistData

/-!
# Rotated Square Boxes Obstacle Problem and Asymptotic Shapes

Rotated square box domain `squareDiamond`, asymptotic union `squareBoxesAsymptotic` of open
`ν⁻¹`-balls, shape characterizations across `R = √2 ν⁻¹`, `R < √2 ν⁻¹`, and `R > √2 ν⁻¹`,
genuine-carrier counterexample `prop_squareBoxes_exterior_counterexample` for the literal
unbounded exterior formula, and the full asymptotic evolution theorem `prop_squareBoxes` in
Section 4.2 of Kuniyasu Misu, *"A game-theoretic approach to the asymptotic behavior of solutions
to an obstacle problem for the mean curvature flow equation"* (`arXiv:2403.00358`), under standard
Lean axioms.

## Main declarations

* `squareDiamond`, `squareBoxesLiteralExterior`, `squareBoxesAsymptotic`: bounded rotated square
  box, literal unbounded exterior formula, and union of open `ν⁻¹`-balls contained in `OPlus`.
* `squareBoxesAsymptotic_eq_ball_of_eq`, `squareBoxesAsymptotic_eq_empty_of_lt`,
  `closure_squareBoxesAsymptotic_eq_of_gt`: exact characterizations of `A` and `closure A`.
* `prop_squareBoxes_exterior_counterexample`: counterexample showing that the literal unbounded
  exterior formula violates both the stated formulas for `A` and the asymptotic lower bound.
* `prop_squareBoxes`: asymptotic convergence of open and closed evolutions `D_t` and `E_t` on
  `squareDiamond R` across all three radius regimes.

## Source correspondence

* `0_main.tex`:
  - `1224–1237`: `squareDiamond`, `squareBoxesAsymptotic`,
    `squareBoxesAsymptotic_eq_ball_of_eq`, `squareBoxesAsymptotic_eq_empty_of_lt`,
    `closure_squareBoxesAsymptotic_eq_of_gt`.
  - `1238–1305` (unlabelled Proposition): `prop_squareBoxes`.

## Formalization Notes

* At `0_main.tex:1232`, the text writes
  `O_+ = ℝ² \ {(p, q) ∈ ℝ² | |p| + |q| ≤ R}` (the unbounded exterior of the closed diamond),
  whereas Figure `\ref{fig:shikaku_waku}` (`shikaku_waku_small.tex:177-248`), the identities
  `A = B_{ν⁻¹}((0, 0))` for `R = √2 ν⁻¹` and `A = ∅` for `R < √2 ν⁻¹` (`0_main.tex:1236`), and
  every step of the proof (`0_main.tex:1259-1305`) use the bounded open rotated square
  `squareDiamond R = {(p, q) ∈ ℝ² | |p| + |q| < R}` (`prop_squareBoxes_exterior_counterexample`,
  `prop_squareBoxes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_00358

open Bornology Filter Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Planar Norm Helpers and Rotated Square Box Carriers -/

private lemma norm_sq_fin2 (u : EuclideanSpace ℝ (Fin 2)) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

private lemma inner_fin2 (u v : EuclideanSpace ℝ (Fin 2)) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  ring

private lemma coord_abs_le_norm (u : EuclideanSpace ℝ (Fin 2)) :
    |u 0| ≤ ‖u‖ ∧ |u 1| ≤ ‖u‖ :=
  ⟨by simpa using PiLp.norm_apply_le u 0, by simpa using PiLp.norm_apply_le u 1⟩

private lemma l1_le_sqrt_two_mul_norm (u : EuclideanSpace ℝ (Fin 2)) :
    |u 0| + |u 1| ≤ Real.sqrt 2 * ‖u‖ := by
  have hsq : (|u 0| + |u 1|) ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, norm_sq_fin2]
    nlinarith [sq_nonneg (|u 0| - |u 1|), sq_abs (u 0), sq_abs (u 1)]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

private lemma continuous_l1_fin2 :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| + |x 1|) :=
  (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).abs).add
    (((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).abs)

private lemma sqrt_two_bounds : (7 / 5 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 :=
  ⟨by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
   by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt zero_le_two (by norm_num)⟩

private lemma sqrt_two_gt_one : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two

/-- Open rotated square box `{x ∈ ℝ² | |x 0| + |x 1| < R}` of `ℓ¹`-radius `R`. -/
def squareDiamond (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x 0| + |x 1| < R}

theorem squareDiamond_def (R : ℝ) :
    squareDiamond R = {x | |x 0| + |x 1| < R} := by
  rw [squareDiamond]

@[simp]
theorem mem_squareDiamond_iff {R : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ squareDiamond R ↔ |x 0| + |x 1| < R := by
  rw [squareDiamond_def]; rfl

/-- For every `R : ℝ`, `squareDiamond R` is open. -/
theorem isOpen_squareDiamond (R : ℝ) : IsOpen (squareDiamond R) := by
  rw [squareDiamond_def]; exact isOpen_lt continuous_l1_fin2 continuous_const

/-- For every `R : ℝ`, `squareDiamond R` is bounded. -/
theorem isBounded_squareDiamond (R : ℝ) : IsBounded (squareDiamond R) := by
  refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2)))
    (r := max R 1)).subset fun x hx ↦ ?_
  rw [mem_squareDiamond_iff] at hx; rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖x‖ ^ 2 < (max R 1) ^ 2 := by
    rw [norm_sq_fin2]; have : |x 0| + |x 1| < max R 1 := hx.trans_le (le_max_left R 1)
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), sq_abs (x 0), sq_abs (x 1)]
  exact (sq_lt_sq₀ (norm_nonneg x) (lt_of_lt_of_le one_pos (le_max_right R 1)).le).mp hsq

/-- For `0 < R`, the closure of `squareDiamond R` is `{x ∈ ℝ² | |x 0| + |x 1| ≤ R}`. -/
theorem closure_squareDiamond_eq {R : ℝ} (hR : 0 < R) :
    closure (squareDiamond R) = {x | |x 0| + |x 1| ≤ R} := by
  refine Subset.antisymm (closure_minimal (fun _ hx ↦ (mem_squareDiamond_iff.mp hx).le)
    (isClosed_le continuous_l1_fin2 continuous_const)) fun x hx ↦ Metric.mem_closure_iff.mpr
      fun ε hε ↦ ?_
  let t : ℝ := min (1 / 2) (ε / (2 * (‖x‖ + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
  have ht_le : t ≤ 1 / 2 := min_le_left _ _
  refine ⟨(1 - t) • x, ?_, ?_⟩
  · rw [mem_squareDiamond_iff]
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
    nlinarith [mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 1 - t)]
  · rw [dist_eq_norm, show x - (1 - t) • x = t • x by module, norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have ht_ub : t * (‖x‖ + 1) ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        (by field_simp [show ‖x‖ + 1 ≠ 0 by positivity])
    nlinarith [ht_pos]

private lemma squareDiamond_ne_univ (R : ℝ) : squareDiamond R ≠ Set.univ := fun hu ↦ by
  have hw := mem_squareDiamond_iff.mp (hu ▸ mem_univ (!₂[max R 0 + 1, 0]))
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, abs_zero, add_zero,
    abs_of_pos (by positivity : 0 < max R 0 + 1)] at hw
  linarith [le_max_left R 0]

/-- Literal unbounded exterior `ℝ² \ {x | |x 0| + |x 1| ≤ R}` of the closed diamond. -/
def squareBoxesLiteralExterior (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Set.univ \ {x | |x 0| + |x 1| ≤ R}

theorem squareBoxesLiteralExterior_def (R : ℝ) :
    squareBoxesLiteralExterior R = Set.univ \ {x | |x 0| + |x 1| ≤ R} := by
  rw [squareBoxesLiteralExterior]

@[simp]
theorem mem_squareBoxesLiteralExterior_iff {R : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ squareBoxesLiteralExterior R ↔ R < |x 0| + |x 1| := by
  rw [squareBoxesLiteralExterior_def]; simp [not_le]

/-- For every `R : ℝ`, `squareBoxesLiteralExterior R` is open. -/
theorem isOpen_squareBoxesLiteralExterior (R : ℝ) :
    IsOpen (squareBoxesLiteralExterior R) := by
  rw [squareBoxesLiteralExterior_def]
  exact isOpen_univ.sdiff (isClosed_le continuous_l1_fin2 continuous_const)

/-- Asymptotic union `⋃ {Metric.ball z ν⁻¹ | Metric.ball z ν⁻¹ ⊆ OPlus}` of open `ν⁻¹`-balls
contained in `OPlus`. -/
def squareBoxesAsymptotic (ν : ℝ) (OPlus : Set (EuclideanSpace ℝ (Fin 2))) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃₀ {B | ∃ z : EuclideanSpace ℝ (Fin 2), B = Metric.ball z ν⁻¹ ∧ B ⊆ OPlus}

theorem squareBoxesAsymptotic_def (ν : ℝ) (OPlus : Set (EuclideanSpace ℝ (Fin 2))) :
    squareBoxesAsymptotic ν OPlus =
      ⋃₀ {B | ∃ z : EuclideanSpace ℝ (Fin 2), B = Metric.ball z ν⁻¹ ∧ B ⊆ OPlus} := by
  rw [squareBoxesAsymptotic]

@[simp]
theorem mem_squareBoxesAsymptotic_iff {ν : ℝ} {OPlus : Set (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ squareBoxesAsymptotic ν OPlus ↔
      ∃ z : EuclideanSpace ℝ (Fin 2), x ∈ Metric.ball z ν⁻¹ ∧ Metric.ball z ν⁻¹ ⊆ OPlus := by
  rw [squareBoxesAsymptotic_def]
  exact ⟨fun ⟨_, ⟨z, rfl, hz⟩, hx⟩ ↦ ⟨z, hx, hz⟩,
    fun ⟨z, hx, hz⟩ ↦ ⟨Metric.ball z ν⁻¹, ⟨z, rfl, hz⟩, hx⟩⟩

/-- For every `ν` and `OPlus`, `squareBoxesAsymptotic ν OPlus` is open. -/
theorem isOpen_squareBoxesAsymptotic (ν : ℝ) (OPlus : Set (EuclideanSpace ℝ (Fin 2))) :
    IsOpen (squareBoxesAsymptotic ν OPlus) := by
  rw [squareBoxesAsymptotic_def]
  exact isOpen_sUnion fun _ ⟨_, hB, _⟩ ↦ hB ▸ Metric.isOpen_ball

private lemma ball_subset_squareDiamond_iff {z : EuclideanSpace ℝ (Fin 2)} {r R : ℝ}
    (hr : 0 < r) :
    Metric.ball z r ⊆ squareDiamond R ↔ |z 0| + |z 1| + Real.sqrt 2 * r ≤ R := by
  constructor
  · intro hsub; by_contra! hgt
    set gap := |z 0| + |z 1| + Real.sqrt 2 * r - R
    let t : ℝ := max 0 (r - gap / (2 * Real.sqrt 2))
    have ht_nn : 0 ≤ t := le_max_left _ _
    have ht_lt : t < r := max_lt hr (sub_lt_self r (div_pos (sub_pos.mpr hgt) (by positivity)))
    let σ₀ : ℝ := if 0 ≤ z 0 then 1 else -1; let σ₁ : ℝ := if 0 ≤ z 1 then 1 else -1
    let x : EuclideanSpace ℝ (Fin 2) := z + (t / Real.sqrt 2) • !₂[σ₀, σ₁]
    have hx_ball : x ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      have hsq : ‖(t / Real.sqrt 2) • (!₂[σ₀, σ₁] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = t ^ 2 := by
        have hs0 : σ₀ ^ 2 = 1 := by dsimp only [σ₀]; split_ifs <;> norm_num
        have hs1 : σ₁ ^ 2 = 1 := by dsimp only [σ₁]; split_ifs <;> norm_num
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt zero_le_two,
          norm_sq_fin2]
        simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hs0, hs1]; ring
      rwa [(sq_eq_sq₀ (norm_nonneg _) ht_nn).mp hsq]
    have hx_sd := mem_squareDiamond_iff.mp (hsub hx_ball)
    have hsign : ∀ a : ℝ, |a + (t / Real.sqrt 2) * (if 0 ≤ a then 1 else -1)| =
        |a| + t / Real.sqrt 2 := fun a ↦ by
      have hd : 0 ≤ t / Real.sqrt 2 := by positivity
      split_ifs with ha
      · rw [mul_one, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
      · rw [mul_neg, mul_one, abs_of_neg (not_le.mp ha), abs_of_neg (by linarith)]; ring
    have hc0 : |x 0| = |z 0| + t / Real.sqrt 2 := hsign (z 0)
    have hc1 : |x 1| = |z 1| + t / Real.sqrt 2 := hsign (z 1)
    have h2t : 2 * (t / Real.sqrt 2) = Real.sqrt 2 * t := by
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']; rw [Real.sq_sqrt zero_le_two]; ring
    have hrt : Real.sqrt 2 * r - Real.sqrt 2 * t ≤ gap / 2 := by
      have h1 : r - t ≤ gap / (2 * Real.sqrt 2) := by
        linarith [le_max_right 0 (r - gap / (2 * Real.sqrt 2))]
      calc
        Real.sqrt 2 * r - Real.sqrt 2 * t = Real.sqrt 2 * (r - t) := by ring
        _ ≤ Real.sqrt 2 * (gap / (2 * Real.sqrt 2)) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
        _ = gap / 2 := by field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    linarith [show gap = |z 0| + |z 1| + Real.sqrt 2 * r - R from rfl]
  · intro hle x hx; rw [Metric.mem_ball, dist_eq_norm] at hx; rw [mem_squareDiamond_iff]
    have h0 : |x 0| ≤ |z 0| + |(x - z) 0| := by
      simpa [PiLp.sub_apply] using abs_add_le (z 0) (x 0 - z 0)
    have h1 : |x 1| ≤ |z 1| + |(x - z) 1| := by
      simpa [PiLp.sub_apply] using abs_add_le (z 1) (x 1 - z 1)
    have hmul := mul_lt_mul_of_pos_left hx (Real.sqrt_pos.mpr zero_lt_two)
    linarith [l1_le_sqrt_two_mul_norm (x - z)]

/-- When `0 < ν` and `R = √2 ν⁻¹`, the asymptotic union
`squareBoxesAsymptotic ν (squareDiamond R)` equals the open centered disk `Metric.ball 0 ν⁻¹`. -/
theorem squareBoxesAsymptotic_eq_ball_of_eq {ν R : ℝ} (hν : 0 < ν)
    (hR : R = Real.sqrt 2 * ν⁻¹) :
    squareBoxesAsymptotic ν (squareDiamond R) = Metric.ball 0 ν⁻¹ := by
  ext x; rw [mem_squareBoxesAsymptotic_iff]
  refine ⟨fun ⟨z, hxz, hz_sub⟩ ↦ ?_, fun hx0 ↦ ⟨0, hx0,
      (ball_subset_squareDiamond_iff (inv_pos.mpr hν)).mpr (by simp [hR])⟩⟩
  have hz_le := (ball_subset_squareDiamond_iff (inv_pos.mpr hν)).mp hz_sub
  rw [hR] at hz_le
  have hz0 : z 0 = 0 :=
    abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (z 1)]) (abs_nonneg _))
  have hz1 : z 1 = 0 :=
    abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg (z 0)]) (abs_nonneg _))
  rwa [show z = 0 by ext i; fin_cases i <;> simp [hz0, hz1]] at hxz

/-- When `0 < ν` and `R < √2 ν⁻¹`, the asymptotic union
`squareBoxesAsymptotic ν (squareDiamond R)` is empty. -/
theorem squareBoxesAsymptotic_eq_empty_of_lt {ν R : ℝ} (hν : 0 < ν)
    (hR : R < Real.sqrt 2 * ν⁻¹) :
    squareBoxesAsymptotic ν (squareDiamond R) = ∅ := by
  ext x; simp only [mem_squareBoxesAsymptotic_iff, mem_empty_iff_false, iff_false, not_exists,
    not_and]
  intro z _ hz_sub
  linarith [(ball_subset_squareDiamond_iff (inv_pos.mpr hν)).mp hz_sub,
    abs_nonneg (z 0), abs_nonneg (z 1)]

private lemma closure_squareBoxesAsymptotic_eq_of_ge {ν R : ℝ} (hν : 0 < ν)
    (hR : Real.sqrt 2 * ν⁻¹ ≤ R) :
    closure (squareBoxesAsymptotic ν (squareDiamond R)) =
      {x | ∃ z : EuclideanSpace ℝ (Fin 2),
        |z 0| + |z 1| ≤ R - Real.sqrt 2 * ν⁻¹ ∧ x ∈ Metric.closedBall z ν⁻¹} := by
  set s := R - Real.sqrt 2 * ν⁻¹
  let K : Set (EuclideanSpace ℝ (Fin 2)) := {z | |z 0| + |z 1| ≤ s}
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∃ z ∈ K, x ∈ Metric.closedBall z ν⁻¹}
  have hK_sub : K ⊆ Metric.closedBall 0 s := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 ≤ s ^ 2 := by
      rw [norm_sq_fin2]
      nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), sq_abs (z 0), sq_abs (z 1),
        show |z 0| + |z 1| ≤ s from hz]
    exact (sq_le_sq₀ (norm_nonneg z) (sub_nonneg.mpr hR)).mp hsq
  have hK_comp : IsCompact K := (isCompact_closedBall 0 s).of_isClosed_subset
    (isClosed_le continuous_l1_fin2 continuous_const) hK_sub
  have hC_img : C = (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      p.1 + p.2) '' (K ×ˢ Metric.closedBall 0 ν⁻¹) := by
    ext x; simp only [C, Set.mem_ofPred_eq, mem_image, mem_prod, Metric.mem_closedBall,
      dist_eq_norm, sub_zero, Prod.exists]
    exact ⟨fun ⟨z, hzK, hxz⟩ ↦ ⟨z, x - z, ⟨hzK, hxz⟩, add_sub_cancel z x⟩,
      fun ⟨z, u, ⟨hzK, hu⟩, heq⟩ ↦ ⟨z, hzK, by simpa [← heq] using hu⟩⟩
  have hC_closed : IsClosed C := by
    rw [hC_img]; exact ((hK_comp.prod (isCompact_closedBall 0 ν⁻¹)).image continuous_add).isClosed
  refine Subset.antisymm (closure_minimal (fun x hx ↦ ?_) hC_closed) fun x ⟨z, hzK, hxz⟩ ↦ ?_
  · obtain ⟨z, hxz, hz_sub⟩ := mem_squareBoxesAsymptotic_iff.mp hx
    have hz_le := (ball_subset_squareDiamond_iff (inv_pos.mpr hν)).mp hz_sub
    exact ⟨z, by linarith [show s = R - Real.sqrt 2 * ν⁻¹ from rfl],
      Metric.ball_subset_closedBall hxz⟩
  · have hz_ball : Metric.ball z ν⁻¹ ⊆ squareBoxesAsymptotic ν (squareDiamond R) := fun w hw ↦
      mem_squareBoxesAsymptotic_iff.mpr ⟨z, hw,
        (ball_subset_squareDiamond_iff (inv_pos.mpr hν)).mpr
          (by have hzk : |z 0| + |z 1| ≤ R - Real.sqrt 2 * ν⁻¹ := hzK; linarith)⟩
    rw [← closure_ball z (inv_pos.mpr hν).ne'] at hxz
    exact closure_mono hz_ball hxz

/-- When `0 < ν` and `√2 ν⁻¹ < R`, the closure of `squareBoxesAsymptotic ν (squareDiamond R)` is
the union of closed `ν⁻¹`-balls centered in `{z ∈ ℝ² | |z 0| + |z 1| ≤ R - √2 ν⁻¹}`. -/
theorem closure_squareBoxesAsymptotic_eq_of_gt {ν R : ℝ} (hν : 0 < ν)
    (hR : Real.sqrt 2 * ν⁻¹ < R) :
    closure (squareBoxesAsymptotic ν (squareDiamond R)) =
      {x | ∃ z : EuclideanSpace ℝ (Fin 2),
        |z 0| + |z 1| ≤ R - Real.sqrt 2 * ν⁻¹ ∧ x ∈ Metric.closedBall z ν⁻¹} :=
  closure_squareBoxesAsymptotic_eq_of_ge hν hR.le

/-! ### Genuine-Carrier Counterexample for the Literal Unbounded Exterior -/

/-- Counterexample on `ℝ²` at `ν = 1` for the literal unbounded exterior
`squareBoxesLiteralExterior R`:
(1) for `R = √2 * 1⁻¹`, `squareBoxesAsymptotic 1 (squareBoxesLiteralExterior R)` does not equal
`Metric.ball 0 1⁻¹`; and
(2) for `R = 1 < √2 * 1⁻¹`, there exist a nonempty bounded open initial set
`D0 ⊆ squareBoxesLiteralExterior 1` and its open evolution `D` such that
`squareBoxesAsymptotic 1 (squareBoxesLiteralExterior 1)` is nonempty and is not contained in
`liminfSets D`. -/
theorem prop_squareBoxes_exterior_counterexample :
    squareBoxesAsymptotic 1 (squareBoxesLiteralExterior (Real.sqrt 2 * (1 : ℝ)⁻¹)) ≠
      Metric.ball 0 (1 : ℝ)⁻¹ ∧
    (1 : ℝ) < Real.sqrt 2 * (1 : ℝ)⁻¹ ∧
    ∃ (D0 : Set (EuclideanSpace ℝ (Fin 2))) (D : ℝ → Set (EuclideanSpace ℝ (Fin 2))),
      D0.Nonempty ∧ IsOpen D0 ∧ IsBounded D0 ∧
      D0 ⊆ squareBoxesLiteralExterior 1 ∧
      IsOpenEvolution 1 D0 ∅ (squareBoxesLiteralExterior 1) D ∧
      squareBoxesAsymptotic 1 (squareBoxesLiteralExterior 1) ≠ ∅ ∧
      ¬ (squareBoxesAsymptotic 1 (squareBoxesLiteralExterior 1) ⊆ liminfSets D) := by
  have hsqrt_gt1 := sqrt_two_gt_one
  let p : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]
  have hp_ball_gt3 : ∀ w ∈ Metric.ball p 1, 3 < |w 0| + |w 1| := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hc0 : |w 0 - 4| ≤ ‖w - p‖ := by
      simpa [p, PiLp.sub_apply] using (coord_abs_le_norm (w - p)).1
    linarith [(abs_le.mp hc0).1, le_abs_self (w 0), abs_nonneg (w 1)]
  have hp_mem_asymp : ∀ R ≤ 2, p ∈ squareBoxesAsymptotic 1 (squareBoxesLiteralExterior R) :=
    fun R hR ↦ mem_squareBoxesAsymptotic_iff.mpr ⟨p, Metric.mem_ball_self (by norm_num),
      fun w hw ↦ mem_squareBoxesLiteralExterior_iff.mpr
        (by linarith [hp_ball_gt3 w (by simpa using hw)])⟩
  have hp_not_ball0 : p ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 : ℝ)⁻¹ := by
    rw [Metric.mem_ball, dist_zero_right, inv_one, not_lt]
    have hsq : ‖p‖ ^ 2 = 4 ^ 2 := by rw [norm_sq_fin2]; simp [p]
    nlinarith [norm_nonneg p]
  let D0 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball p (1 / 2)
  have hD0_sub : D0 ⊆ squareBoxesLiteralExterior 1 := fun w hw ↦
    mem_squareBoxesLiteralExterior_iff.mpr
      (by linarith [hp_ball_gt3 w (Metric.ball_subset_ball (by norm_num) hw)])
  obtain ⟨⟨D, hD⟩, _⟩ := exists_open_and_closed_evolution (d := 2) (by decide) 1
    Metric.isOpen_ball Metric.isBounded_ball isOpen_empty
    (isOpen_squareBoxesLiteralExterior 1) (empty_subset D0) hD0_sub
  obtain ⟨⟨D_free, hD_free⟩, ⟨E_free, hE_free⟩⟩ :=
    exists_open_and_closed_evolution (d := 2) (by decide) 1 Metric.isOpen_ball
      Metric.isBounded_ball isOpen_empty isOpen_univ (empty_subset D0) (subset_univ D0)
  have hD_sub_E : ∀ t ≥ 0, D t ⊆ E_free t := fun t ht ↦
    (isOpenEvolution_mono hD hD_free Subset.rfl Subset.rfl (subset_univ _) t ht).trans
      (isOpenEvolution_subset_isClosedEvolution hD_free hE_free
        subset_closure subset_closure subset_closure t ht)
  have hp_not_hull : p ∉ nuHull 1 ∅ := by
    rw [mem_nuHull_iff]; push Not; refine ⟨!₂[10, 0], empty_subset _, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, inv_one, not_le]
    have hsq : ‖p - (!₂[10, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 36 := by
      rw [norm_sq_fin2]; simp [p]; norm_num
    nlinarith [norm_nonneg (p - (!₂[10, 0] : EuclideanSpace ℝ (Fin 2)))]
  have hD0_ball10 : D0 ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 10 := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw; rw [Metric.mem_ball, dist_zero_right]
    have hp4 : ‖p‖ = 4 := (sq_eq_sq₀ (norm_nonneg p) (by norm_num)).mp
      (by rw [norm_sq_fin2]; simp [p])
    have htri : ‖w‖ ≤ ‖w - p‖ + ‖p‖ := by simpa using norm_add_le (w - p) p
    linarith
  have ha : (-1 : ℝ) < 0 := by norm_num
  set ψPlus := canonicalUpperObs (-1) 10 (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨τ, hτ, c, hc, ε₀, hε₀, hgame⟩ := carol_nuHull_compl_gameValue_bound (ν := 1) (a := -1)
    one_pos ha (empty_subset D0) (condA1_iff 1 D0 |>.mpr ⟨p, 1 / 2, by norm_num, Subset.rfl⟩)
    ψPlus hp_not_hull
  have hD0_u : D0 ≠ Set.univ := fun hu ↦ by
    have h := Metric.mem_ball.mp (hD0_ball10 (hu ▸ mem_univ !₂[20, 0]))
    rw [dist_zero_right] at h
    have hsq : ‖(!₂[20, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 20 ^ 2 := by rw [norm_sq_fin2]; simp
    nlinarith [norm_nonneg (!₂[20, 0] : EuclideanSpace ℝ (Fin 2))]
  have hp_in1 := hp_mem_asymp 1 (by norm_num)
  refine ⟨fun heq ↦ hp_not_ball0
      (heq ▸ hp_mem_asymp _ (by rw [inv_one, mul_one]; linarith [sqrt_two_bounds.2])),
    by simpa using hsqrt_gt1, D0, D, ⟨p, Metric.mem_ball_self (by norm_num)⟩, Metric.isOpen_ball,
    Metric.isBounded_ball, hD0_sub, hD, Set.Nonempty.ne_empty ⟨p, hp_in1⟩, fun hsub ↦ ?_⟩
  rw [liminfSets_def] at hsub
  obtain ⟨τ₁, _, h_all⟩ := by simpa only [mem_iUnion, mem_iInter] using hsub hp_in1
  have ht_τ : τ < max τ τ₁ + 1 := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  refine notMem_closedEvolution_of_eventually_gameValue_le (d := 2) (by decide) 1
    ⟨2, lipschitzWith_signedDistPlateau (-1) ∅⟩ ⟨2, lipschitzWith_canonicalUpperObs (-1) 10 univ⟩
    (continuous_signedDistPlateau (-1) D0)
    (initialPlateau_signedDistPlateau ha Metric.isBounded_ball)
    (fun y ↦ ⟨signedDistPlateau_mono ha (empty_subset D0) hD0_u y,
      signedDistPlateau_le_canonicalUpperObs (by decide) ha (by norm_num)
        hD0_ball10 (subset_univ D0) y⟩)
    ⟨1, one_pos, fun y _ ↦ ⟨by simp, le_canonicalUpperObs ha 10 Set.univ y⟩⟩
    (setOf_nonneg_signedDistPlateau ha Metric.isOpen_ball).symm
    (setOf_nonneg_signedDistPlateau ha isOpen_empty).symm
    (setOf_nonneg_canonicalUpperObs ha isOpen_univ).symm hE_free (hτ.trans ht_τ).le
    (neg_lt_zero.mpr hc) (Filter.mem_of_superset (Ioo_mem_nhdsGT hε₀) fun ε hε ↦
      hgame (max τ τ₁ + 1) ht_τ ε hε)
    (hD_sub_E _ (hτ.trans ht_τ).le (h_all _ (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))))

/-! ### Axial Symmetry, Corner Pockets, and Moving-Circle Game Bounds -/

private def isAxialUnit (e : EuclideanSpace ℝ (Fin 2)) : Prop :=
  e = !₂[0, 1] ∨ e = !₂[0, -1] ∨ e = !₂[1, 0] ∨ e = !₂[-1, 0]

private lemma axial_norm {e : EuclideanSpace ℝ (Fin 2)} (he : isAxialUnit e) : ‖e‖ = 1 := by
  have hsq : ‖e‖ ^ 2 = 1 := by
    rcases he with rfl | rfl | rfl | rfl <;> (rw [norm_sq_fin2]; simp)
  nlinarith [norm_nonneg e]

private lemma axial_l1 {e : EuclideanSpace ℝ (Fin 2)} (he : isAxialUnit e)
    (w : EuclideanSpace ℝ (Fin 2)) :
    |⟪w, e⟫| + |⟪w, perp2 e⟫| = |w 0| + |w 1| := by
  rcases he with rfl | rfl | rfl | rfl <;> simp [inner_fin2, abs_neg, add_comm]

private lemma axial_norm_sub_sq {e : EuclideanSpace ℝ (Fin 2)} (he : isAxialUnit e)
    (w : EuclideanSpace ℝ (Fin 2)) (y_c : ℝ) :
    ‖w - y_c • e‖ ^ 2 = ⟪w, perp2 e⟫ ^ 2 + (⟪w, e⟫ - y_c) ^ 2 := by
  rcases he with rfl | rfl | rfl | rfl
  · rw [norm_sq_fin2]; simp [inner_fin2]
  · rw [norm_sq_fin2]; simp [inner_fin2]; ring
  · rw [norm_sq_fin2]; simp [inner_fin2]; ring
  · rw [norm_sq_fin2]; simp [inner_fin2]; ring

private lemma axial_quadrant_cover (w : EuclideanSpace ℝ (Fin 2)) :
    ∃ e : EuclideanSpace ℝ (Fin 2), isAxialUnit e ∧ |⟪w, perp2 e⟫| ≤ ⟪w, e⟫ := by
  rcases le_or_gt |w 0| |w 1| with h01 | h10
  · rcases le_or_gt 0 (w 1) with hw1 | hw1
    · exact ⟨!₂[0, 1], Or.inl rfl, by
        simpa [inner_fin2, abs_of_nonneg hw1] using h01⟩
    · exact ⟨!₂[0, -1], Or.inr (Or.inl rfl), by
        simpa [inner_fin2, abs_of_neg hw1] using h01⟩
  · rcases le_or_gt 0 (w 0) with hw0 | hw0
    · exact ⟨!₂[1, 0], Or.inr (Or.inr (Or.inl rfl)), by
        simpa [inner_fin2] using (h10.trans_eq (abs_of_nonneg hw0)).le⟩
    · exact ⟨!₂[-1, 0], Or.inr (Or.inr (Or.inr rfl)), by
        simpa [inner_fin2] using (h10.trans_eq (abs_of_neg hw0)).le⟩

private lemma corner_pocket_of_notMem_closure_asymptotic {ν R : ℝ} (hν : 0 < ν)
    (hR : Real.sqrt 2 * ν⁻¹ ≤ R) {x : EuclideanSpace ℝ (Fin 2)}
    (hx_cl : |x 0| + |x 1| ≤ R)
    (hx_not : x ∉ closure (squareBoxesAsymptotic ν (squareDiamond R))) :
    let s := R - Real.sqrt 2 * ν⁻¹
    ∃ e : EuclideanSpace ℝ (Fin 2), isAxialUnit e ∧
      |⟪x, perp2 e⟫| + s < ⟪x, e⟫ ∧ ν⁻¹ < ‖x - s • e‖ := by
  intro s; have hs_nn : 0 ≤ s := sub_nonneg.mpr hR
  rw [closure_squareBoxesAsymptotic_eq_of_ge hν hR] at hx_not
  simp only [Set.mem_ofPred_eq, not_exists, not_and, Metric.mem_closedBall, dist_eq_norm,
    not_le] at hx_not
  obtain ⟨e, he, hcone0⟩ := axial_quadrant_cover x
  have he_norm : ‖e‖ = 1 := axial_norm he
  have hse_l1 : |(s • e) 0| + |(s • e) 1| ≤ s := by
    rw [← axial_l1 he (s • e), inner_smul_left, inner_smul_left, starRingEnd_apply,
      star_trivial, real_inner_self_eq_norm_sq, he_norm, inner_self_perp2, one_pow, mul_one,
      mul_zero, abs_zero, add_zero, abs_of_nonneg hs_nn]
  refine ⟨e, he, ?_, hx_not (s • e) hse_l1⟩
  by_contra! hle_cone
  set v := ⟪x, e⟫; set u := ⟪x, perp2 e⟫
  have hv_nn : 0 ≤ v := (abs_nonneg u).trans hcone0
  have hl1_x : v + |u| ≤ s + Real.sqrt 2 * ν⁻¹ := by
    have h1 := axial_l1 he x; change |v| + |u| = |x 0| + |x 1| at h1
    rw [abs_of_nonneg hv_nn] at h1; linarith
  rcases le_or_gt (v + |u|) s with h_in_s | h_gt_s
  · have h0 := hx_not x (by
      rw [← axial_l1 he x]; change |v| + |u| ≤ s; rwa [abs_of_nonneg hv_nn])
    rw [sub_self, norm_zero] at h0; linarith [inv_pos.mpr hν]
  · set α := (v - |u| + s) / 2; set β_abs := (|u| - v + s) / 2
    let β : ℝ := if 0 ≤ u then β_abs else -β_abs
    have hα_nn : 0 ≤ α := by dsimp only [α]; linarith
    have hβ_nn : 0 ≤ β_abs := by dsimp only [β_abs]; linarith
    let z : EuclideanSpace ℝ (Fin 2) := α • e + β • perp2 e
    have hze : ⟪z, e⟫ = α := by
      simp [z, inner_add_left, inner_smul_left, he_norm, inner_perp2_self]
    have hzp : ⟪z, perp2 e⟫ = β := by
      simp [z, inner_add_left, inner_smul_left, norm_perp2, he_norm, inner_self_perp2]
    have hβ_eq : |β| = β_abs := by dsimp only [β]; split_ifs <;> simp [abs_of_nonneg hβ_nn]
    have hz_l1 : |z 0| + |z 1| ≤ s := by
      rw [← axial_l1 he z, hze, hzp, abs_of_nonneg hα_nn, hβ_eq]; dsimp only [α, β_abs]; linarith
    have hp_sq : (u - β) ^ 2 = ((v + |u| - s) / 2) ^ 2 := by
      dsimp only [β, β_abs]; split_ifs with hu0
      · rw [abs_of_nonneg hu0]; ring
      · rw [abs_of_neg (not_le.mp hu0)]; ring
    have he_sq : (v - α) ^ 2 = ((v + |u| - s) / 2) ^ 2 := by dsimp only [α]; ring
    have hxz_sq : ‖x - z‖ ^ 2 = (v + |u| - s) ^ 2 / 2 := by
      have h0 := axial_norm_sub_sq he (x - z) 0
      rw [zero_smul, sub_zero, sub_zero, inner_sub_left, inner_sub_left, hze, hzp] at h0
      change ‖x - z‖ ^ 2 = _; rw [h0]; change (u - β) ^ 2 + (v - α) ^ 2 = _
      rw [hp_sq, he_sq]; ring
    have hsq_le : ‖x - z‖ ^ 2 ≤ (ν⁻¹) ^ 2 := by
      rw [hxz_sq]
      have hbd : (v + |u| - s) ^ 2 ≤ (Real.sqrt 2 * ν⁻¹) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      rw [mul_pow, Real.sq_sqrt zero_le_two] at hbd; linarith
    linarith [(sq_le_sq₀ (norm_nonneg _) (inv_pos.mpr hν).le).mp hsq_le, hx_not z hz_l1]

private lemma carol_pmds_one_step {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ y z z' : EuclideanSpace ℝ (Fin 2),
      ∀ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
        Orthonormal ℝ v → ‖w‖ = 1 → ‖z' - z‖ ≤ (δ / 2) * ν ^ 2 * ε ^ 2 →
        y ∈ (Metric.closedBall z (ν⁻¹ - δ))ᶜ →
        ∃ b : Fin 1 → Bool, y + playerStep ε ν v w b ∈ (Metric.closedBall z' (ν⁻¹ - δ))ᶜ := by
  obtain ⟨ε₀, hε₀, hpmds⟩ := lem_pmds_part1_carol hν hδ
  refine ⟨ε₀, hε₀, fun ε hε y z z' v w hv hw hzz' hy ↦ ?_⟩
  obtain ⟨b₀, hb₀⟩ := exists_isCarolConcentric y z ν ε v w
  let z_seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun m ↦ if m = 0 then z else z'
  let x_seq : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec y fun m prev ↦ prev + playerStep ε ν v w
    (if m = 0 then b₀ else Classical.choose (exists_isCarolConcentric prev z' ν ε v w))
  let b_seq : ℕ → Fin 1 → Bool := fun m ↦
    if m = 0 then b₀ else Classical.choose (exists_isCarolConcentric (x_seq m) z' ν ε v w)
  have hcarol : IsPushMovingCircleCarol x_seq z_seq ν ε (fun _ ↦ v) (fun _ ↦ w) b_seq
      ((δ / 2) * ν ^ 2 * ε ^ 2) := by
    rw [isPushMovingCircleCarol_def]; refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩ <;> rcases m with _ | m
    · simpa [z_seq] using hzz'
    · simp only [z_seq, Nat.succ_ne_zero, ↓reduceIte, sub_self, norm_zero]; positivity
    · simpa [x_seq, z_seq, b_seq] using hb₀
    · simpa [z_seq, b_seq] using
        Classical.choose_spec (exists_isCarolConcentric (x_seq (m + 1)) z' ν ε v w)
  exact ⟨b₀, by
    simpa [x_seq, z_seq, b_seq] using hpmds ε hε x_seq z_seq (fun _ ↦ v)
      (fun _ ↦ w) b_seq (fun _ ↦ rfl) (fun _ ↦ hv) (fun _ ↦ hw) hcarol
      (by simpa [x_seq, z_seq] using hy) 1⟩

private lemma paul_pmds_one_step {ν δ : ℝ} (hν : 0 < ν) (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ y z z' : EuclideanSpace ℝ (Fin 2),
      ∀ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)) (b : Fin 1 → Bool),
        IsPaulConcentric y z v w → ‖z' - z‖ ≤ (ν ^ 2 * δ / (2 * (1 + ν * δ))) * ε ^ 2 →
        y ∈ Metric.closedBall z (ν⁻¹ + δ) →
        y + playerStep ε ν v w b ∈ Metric.closedBall z' (ν⁻¹ + δ) := by
  obtain ⟨ε₀, hε₀, hpmds⟩ := lem_pmds_part2 hν hδ
  refine ⟨ε₀, hε₀, fun ε hε y z z' v w b hp hzz' hy ↦ ?_⟩
  let z_seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun m ↦ if m = 0 then z else z'
  let x_seq : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec y fun m prev ↦ prev + playerStep ε ν
    (if m = 0 then v else Classical.choose (exists_isPaulConcentric (by decide) prev z'))
    (if m = 0 then w else
      Classical.choose (Classical.choose_spec (exists_isPaulConcentric (by decide) prev z'))) b
  let v_seq : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun m ↦
    if m = 0 then v else Classical.choose (exists_isPaulConcentric (by decide) (x_seq m) z')
  let w_seq : ℕ → EuclideanSpace ℝ (Fin 2) := fun m ↦ if m = 0 then w else
    Classical.choose (Classical.choose_spec (exists_isPaulConcentric (by decide) (x_seq m) z'))
  have hpaul : IsPushMovingCirclePaul x_seq z_seq v_seq w_seq
      ((ν ^ 2 * δ / (2 * (1 + ν * δ))) * ε ^ 2) := by
    rw [isPushMovingCirclePaul_def]; refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩ <;> rcases m with _ | m
    · simpa [z_seq] using hzz'
    · simp only [z_seq, Nat.succ_ne_zero, ↓reduceIte, sub_self, norm_zero]; positivity
    · simpa [x_seq, z_seq, v_seq, w_seq] using hp
    · simpa [z_seq, v_seq, w_seq] using Classical.choose_spec
        (Classical.choose_spec (exists_isPaulConcentric (by decide) (x_seq (m + 1)) z'))
  simpa [x_seq, z_seq, v_seq, w_seq] using hpmds ε hε x_seq z_seq v_seq w_seq (fun _ ↦ b)
    (fun _ ↦ rfl) hpaul (by simpa [x_seq, z_seq] using hy) 1

private lemma carol_finite_horizon_quit_bound {ν c : ℝ} (hν : 0 ≤ ν)
    {ψMinus ψPlus : EuclideanSpace ℝ (Fin 2) → ℝ} (u0 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hψm : ∀ y, ψMinus y ≤ -c) {ε : ℝ}
    (W : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (M : ℕ) (hWM : ∀ n ≥ M, W n = ∅)
    (hW_step : ∀ n < M, ∀ y ∈ W n, ψPlus y ≤ -c ∨
      ∀ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
        Orthonormal ℝ v → ‖w‖ = 1 →
        ∃ b : Fin 1 → Bool, y + playerStep ε ν v w b ∈ W (n + 1) ∪ {z | ψPlus z ≤ -c})
    {N : ℕ} (hN : M + 1 ≤ N) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ W 0 ∪ {z | ψPlus z ≤ -c}) :
    gameValueRounds ν ψMinus ψPlus u0 0 ε N x ≤ -c := by
  let Quit : Set (EuclideanSpace ℝ (Fin 2)) := {z | ψPlus z ≤ -c}
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦
    if k = 0 then ∅ else if k ≤ N then W (N - k) ∪ Quit else ∅
  have hS_step : ∀ k : ℕ, ∀ y ∈ S (k + 1), ψMinus y ≤ -c ∧
      (ψPlus y ≤ -c ∨ ∀ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
        Orthonormal ℝ v → ‖w‖ = 1 → ∃ b : Fin 1 → Bool, y + playerStep ε ν v w b ∈ S k) := by
    intro k y hy; refine ⟨hψm y, ?_⟩
    simp only [S, Nat.succ_ne_zero, ↓reduceIte] at hy; split_ifs at hy with hk1N
    · rcases hy with hyW | hyQ
      · have hn_lt : N - (k + 1) < M := by by_contra! hge; rw [hWM _ hge] at hyW; exact hyW
        rcases hW_step (N - (k + 1)) hn_lt y hyW with hq | hst
        · exact Or.inl hq
        · refine Or.inr fun v w hv hw ↦ ?_; obtain ⟨b, hb⟩ := hst v w hv hw
          exact ⟨b, by simp only [S, show k ≠ 0 by omega, show k ≤ N by omega, ↓reduceIte,
            show N - k = N - (k + 1) + 1 by omega]; exact hb⟩
      · exact Or.inl hyQ
    · exact hy.elim
  exact gameValueRounds_le_of_carol_invariant hν (by decide) S (by simp [S]) hS_step N x
    (by simp only [S, show N ≠ 0 by omega, le_rfl, ↓reduceIte, Nat.sub_self]; exact hx)

private lemma psiPlus_le_neg_of_l1_gt {R δ₂ : ℝ} (hδ₂ : 0 < δ₂) (hδ₂_le : δ₂ ≤ 1)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : R + 2 * δ₂ < |y 0| + |y 1|) :
    signedDistPlateau (-1) (squareDiamond R) y ≤ -δ₂ := by
  refine signedDistPlateau_le_neg_of_notMem_thickening hδ₂ (by linarith)
    (squareDiamond_ne_univ R) fun hmem ↦ ?_
  obtain ⟨u, hu, hyu⟩ := Metric.mem_thickening_iff.mp hmem
  rw [mem_squareDiamond_iff] at hu; rw [dist_eq_norm] at hyu
  have hc := coord_abs_le_norm (y - u)
  have hc0 : |y 0 - u 0| ≤ ‖y - u‖ := by simpa [PiLp.sub_apply] using hc.1
  have hc1 : |y 1 - u 1| ≤ ‖y - u‖ := by simpa [PiLp.sub_apply] using hc.2
  have h0 : |y 0| ≤ |u 0| + ‖y - u‖ := by
    have h := abs_add_le (y 0 - u 0) (u 0); simp only [sub_add_cancel] at h; linarith
  have h1 : |y 1| ≤ |u 1| + ‖y - u‖ := by
    have h := abs_add_le (y 1 - u 1) (u 1); simp only [sub_add_cancel] at h; linarith
  linarith

private lemma step_norm_le_of_small {ν ε δ_step : ℝ} (hν : 0 < ν) (hε0 : 0 < ε)
    (hε1 : ε ≤ 1) (hε_bd : ε ≤ δ_step / (Real.sqrt 2 + ν + 1))
    {v : Fin 1 → EuclideanSpace ℝ (Fin 2)} {w : EuclideanSpace ℝ (Fin 2)}
    (hv : Orthonormal ℝ v) (hw : ‖w‖ = 1) (b : Fin 1 → Bool) :
    ‖playerStep ε ν v w b‖ ≤ δ_step := by
  have h1 := norm_playerStep_le hε0.le ν hv hw b
  rw [show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num, mul_one, abs_of_pos hν] at h1
  have hmul := (le_div_iff₀ (by positivity : 0 < Real.sqrt 2 + ν + 1)).mp hε_bd
  have hε_sq : ε ^ 2 ≤ ε := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hε_sq hν.le]

/-! #### Case 1.1: Paul's Dyadic `0`-Concentric Bound -/

private lemma T_op_four_quarter_lt {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hε_bd : ε ≤ Real.sqrt 2 * ν⁻¹) (R : ℝ) :
    (T_op ν ((ε / 2) ^ 2))^[4] R < T_op ν (ε ^ 2) R := by
  set h := ε ^ 2; have hh : 0 < h := sq_pos_of_pos hε
  rw [show (ε / 2) ^ 2 = (h / 2) / 2 by ring]
  change T_op ν ((h / 2) / 2) (T_op ν ((h / 2) / 2)
    (T_op ν ((h / 2) / 2) (T_op ν ((h / 2) / 2) R))) < T_op ν h R
  set R₂ := T_op ν ((h / 2) / 2) (T_op ν ((h / 2) / 2) R)
  have hR₂_ge : ν * (h / 2) ≤ R₂ := by
    have h2 := sq_mul_le_two_of_le hν hε.le hε_bd
    have hsq_le : (ν * (h / 2)) ^ 2 ≤ 2 * ((h / 2) / 2) := by
      have : (ν * (h / 2)) ^ 2 = (ν ^ 2 * h) * (h / 4) := by dsimp only [h]; ring
      linarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ h / 4)]
    have h1 := Real.sqrt_le_sqrt (hsq_le.trans (le_add_of_nonneg_left (sq_nonneg
      (T_op ν ((h / 2) / 2) R - ν * ((h / 2) / 2)))))
    rw [Real.sqrt_sq (by positivity : 0 ≤ ν * (h / 2))] at h1
    exact h1.trans_eq (T_op_def _ _ _).symm
  exact ((T_op_half_twice_lt hν (half_pos hh) R₂).trans_le
    (T_op_mono (by positivity) hR₂_ge (T_op_half_twice_lt hν (half_pos hh) R).le)).trans
      (T_op_half_twice_lt hν hh R)

private lemma T_op_iterate_four_mul_le {ν ε r₀ : ℝ} (hν : 0 < ν) (hε : 0 < ε)
    (hε_bd : ε ≤ Real.sqrt 2 * ν⁻¹) (hr_lo : ν * ε ^ 2 ≤ r₀) (hr_hi : r₀ < ν⁻¹) :
    ∀ k : ℕ, (T_op ν ((ε / 2) ^ 2))^[4 * k] r₀ ≤ (T_op ν (ε ^ 2))^[k] r₀ := by
  have hlo_half : ν * (ε / 2) ^ 2 ≤ r₀ := by
    linarith [show ν * (ε / 2) ^ 2 = (ν * ε ^ 2) / 4 by ring, mul_nonneg hν.le (sq_nonneg ε)]
  obtain ⟨_, hmono_half⟩ := T_op_iterate_lt_monotone hν (half_pos hε) hlo_half
    (hr_hi.trans (by linarith [show 0 < ν / 2 * (ε / 2) ^ 2 by positivity]))
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 + 4 * k by omega, Function.iterate_add_apply,
      Function.iterate_succ_apply' (T_op ν (ε ^ 2)) k r₀]
    have h4 := (T_op_four_quarter_lt hν hε hε_bd ((T_op ν ((ε / 2) ^ 2))^[4 * k] r₀)).le
    have hge_r₀ : r₀ ≤ (T_op ν ((ε / 2) ^ 2))^[4 * k] r₀ := by
      simpa using hmono_half.monotone (Nat.zero_le (4 * k))
    exact h4.trans (T_op_mono (sq_nonneg ε) (hr_lo.trans hge_r₀) ih)

private lemma plateau_local_bounds {R : ℝ} (D0 : Set (EuclideanSpace ℝ (Fin 2))) :
    (∀ R_b : ℝ, ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_b,
      |signedDistPlateau (-1) (∅ : Set (EuclideanSpace ℝ (Fin 2))) y| ≤ M ∧
      |signedDistPlateau (-1) (squareDiamond R) y| ≤ M) ∧
    (∀ R_b : ℝ, ∃ M : ℝ, ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_b,
      |signedDistPlateau (-1) D0 y| ≤ M) := by
  refine ⟨fun R_b ↦ ?_, fun R_b ↦ ?_⟩
  · obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_b
      ).exists_bound_of_continuousOn
      (continuous_signedDistPlateau (-1) (squareDiamond R)).continuousOn
    exact ⟨max 1 M, fun y hy ↦ ⟨by simp [le_max_left 1 M],
      (by simpa [Real.norm_eq_abs] using hM y hy :
        |signedDistPlateau (-1) (squareDiamond R) y| ≤ M).trans (le_max_right 1 M)⟩⟩
  · obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R_b
      ).exists_bound_of_continuousOn (continuous_signedDistPlateau (-1) D0).continuousOn
    exact ⟨M, fun y hy ↦ by simpa [Real.norm_eq_abs] using hM y hy⟩

private lemma squareBoxes_paul_ball_seq_bound {ν R : ℝ} (hν : 0 < ν)
    (_hR : R = Real.sqrt 2 * ν⁻¹) {D0 : Set (EuclideanSpace ℝ (Fin 2))}
    (hball_sub : Metric.ball 0 ν⁻¹ ⊆ D0) (hD0_sub : D0 ⊆ squareDiamond R)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball 0 ν⁻¹) {t : ℝ} (ht : 0 < t) :
    ∃ (c : ℝ) (εSeq : ℕ → ℝ), 0 < c ∧ (∀ n, 0 < εSeq n) ∧ Tendsto εSeq atTop (𝓝 0) ∧
      ∀ n, c ≤ gameValue ν (signedDistPlateau (-1) ∅)
        (signedDistPlateau (-1) (squareDiamond R))
        (signedDistPlateau (-1) D0) 0 x t (εSeq n) := by
  have hx_norm : ‖x‖ < ν⁻¹ := by simpa [Metric.mem_ball, dist_zero_right] using hx
  set r₀ : ℝ := max ‖x‖ (ν⁻¹ / 2)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by positivity) (le_max_right ‖x‖ (ν⁻¹ / 2))
  have hr₀_lt : r₀ < ν⁻¹ := max_lt hx_norm (half_lt_self (inv_pos.mpr hν))
  obtain ⟨ε₁, hε₁_pos, h0815⟩ := lem_0815 hν ht hr₀_pos hr₀_lt
  set ε_cap : ℝ := min ε₁ (min (Real.sqrt 2 * ν⁻¹) (Real.sqrt (r₀ / (2 * ν))))
  have hε_cap_pos : 0 < ε_cap := lt_min hε₁_pos
    (lt_min (by positivity) (Real.sqrt_pos.mpr (div_pos hr₀_pos (by positivity))))
  set ε_base : ℝ := ε_cap / 2
  have hε_base_pos : 0 < ε_base := half_pos hε_cap_pos
  have hε_base_lt : ε_base < ε_cap := half_lt_self hε_cap_pos
  have hε_base_bd : ε_base ≤ Real.sqrt 2 * ν⁻¹ :=
    hε_base_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h2ν_r₀ : 2 * ν * ε_base ^ 2 ≤ r₀ := by
    have hsq : ε_base ^ 2 ≤ r₀ / (2 * ν) :=
      (pow_le_pow_left₀ hε_base_pos.le
        (hε_base_lt.le.trans ((min_le_right _ _).trans (min_le_right _ _))) 2).trans_eq
        (Real.sq_sqrt (by positivity))
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq
      (mul_div_cancel₀ r₀ (by positivity))
  set R_star : ℝ := (T_op ν (ε_base ^ 2))^[numRounds t ε_base] r₀
  have hR_star_lt : R_star < ν⁻¹ :=
    h0815 ε_base ⟨hε_base_pos, hε_base_lt.trans_le (min_le_left _ _)⟩
  let εSeq : ℕ → ℝ := fun n ↦ ε_base * (2⁻¹ : ℝ) ^ n
  have hεSeq_pos : ∀ n, 0 < εSeq n := fun n ↦ mul_pos hε_base_pos (by positivity)
  have hεSeq_le : ∀ n, εSeq n ≤ ε_base := fun n ↦
    mul_le_of_le_one_right hε_base_pos.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hεSeq_lim : Tendsto εSeq atTop (𝓝 0) := by
    simpa [εSeq, mul_zero] using (tendsto_const_nhds (x := ε_base)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num))
  have hdyadic_le : ∀ n, (T_op ν ((εSeq n) ^ 2))^[numRounds t (εSeq n)] r₀ ≤ R_star := by
    intro n; induction n with
    | zero => simp [εSeq, R_star]
    | succ n ih =>
      rw [show εSeq (n + 1) = εSeq n / 2 by simp only [εSeq, pow_succ]; ring]
      have hεn_pos : 0 < εSeq n := hεSeq_pos n
      have hν_r₀ : ν * (εSeq n) ^ 2 ≤ r₀ := by
        have hsq : (εSeq n) ^ 2 ≤ ε_base ^ 2 := pow_le_pow_left₀ hεn_pos.le (hεSeq_le n) 2
        nlinarith
      have hrounds : numRounds t (εSeq n / 2) ≤ 4 * numRounds t (εSeq n) := by
        rw [numRounds_def, numRounds_def]; refine Nat.ceil_le.mpr ?_
        have h1 := Nat.le_ceil (t / (εSeq n) ^ 2)
        rw [show t / (εSeq n / 2) ^ 2 = 4 * (t / (εSeq n) ^ 2) by ring, Nat.cast_mul,
          Nat.cast_ofNat]
        linarith
      have hlo_half : ν * (εSeq n / 2) ^ 2 ≤ r₀ := by
        linarith [show ν * (εSeq n / 2) ^ 2 = (ν * (εSeq n) ^ 2) / 4 by ring,
          mul_nonneg hν.le (sq_nonneg (εSeq n))]
      obtain ⟨_, hmono_h⟩ := T_op_iterate_lt_monotone hν (half_pos hεn_pos) hlo_half
        (hr₀_lt.trans (by linarith [show 0 < ν / 2 * (εSeq n / 2) ^ 2 by positivity]))
      exact (hmono_h.monotone hrounds).trans
        ((T_op_iterate_four_mul_le hν hεn_pos ((hεSeq_le n).trans hε_base_bd)
          hν_r₀ hr₀_lt _).trans ih)
  have ha : (-1 : ℝ) < 0 := by norm_num
  have hSD_u : squareDiamond R ≠ Set.univ := squareDiamond_ne_univ R
  have hD0_u : D0 ≠ Set.univ := fun hu ↦ hSD_u (eq_univ_of_univ_subset (hu ▸ hD0_sub))
  set c : ℝ := ν⁻¹ - R_star
  have hc_bnd : ∀ S : Set (EuclideanSpace ℝ (Fin 2)), Metric.ball 0 ν⁻¹ ⊆ S → S ≠ Set.univ →
      ∀ y, ‖y‖ ≤ R_star → c ≤ signedDistPlateau (-1) S y := fun S hS hSu y hy ↦ by
    have h1 := signedDistPlateau_mono ha hS hSu y
    rw [signedDistPlateau_ball_zero (by decide) ha (inv_pos.mpr hν) y] at h1
    exact (le_max_of_le_right (by dsimp only [c]; linarith)).trans h1
  obtain ⟨hloc_ψ, hloc_u0⟩ := plateau_local_bounds (R := R) D0
  refine ⟨c, εSeq, sub_pos.mpr hR_star_lt, hεSeq_pos, hεSeq_lim, fun n ↦ ?_⟩
  set ε := εSeq n; have hε_pos : 0 < ε := hεSeq_pos n
  have h2ν_ε : 2 * ν * ε ^ 2 ≤ r₀ := by
    have hsq : ε ^ 2 ≤ ε_base ^ 2 := pow_le_pow_left₀ hε_pos.le (hεSeq_le n) 2; nlinarith
  have hν_ε : ν * ε ^ 2 ≤ r₀ := by linarith [mul_nonneg hν.le (sq_nonneg ε)]
  obtain ⟨_, hmono_ε⟩ := T_op_iterate_lt_monotone hν hε_pos hν_ε
    (hr₀_lt.trans (by linarith [show 0 < ν / 2 * ε ^ 2 by positivity]))
  set N := numRounds t ε
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦
    if k ≤ N then Metric.closedBall 0 ((T_op ν (ε ^ 2))^[N - k] r₀) else ∅
  have hS0 : ∀ y ∈ S 0, c ≤ signedDistPlateau (-1) D0 y := fun y hy ↦ by
    simp only [S, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Metric.mem_closedBall,
      dist_zero_right] at hy
    exact hc_bnd D0 hball_sub hD0_u y (hy.trans (hdyadic_le n))
  have hS_step : ∀ k : ℕ, ∀ y ∈ S (k + 1), c ≤ signedDistPlateau (-1) ∅ y ∨
      (c ≤ signedDistPlateau (-1) (squareDiamond R) y ∧
        ∃ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
          Orthonormal ℝ v ∧ ‖w‖ = 1 ∧ ∀ b : Fin 1 → Bool, y + playerStep ε ν v w b ∈ S k) := by
    intro k y hy; simp only [S] at hy; split_ifs at hy with hk1N
    · rw [Metric.mem_closedBall, dist_zero_right] at hy
      set r_curr := (T_op ν (ε ^ 2))^[N - (k + 1)] r₀
      refine Or.inr ⟨hc_bnd (squareDiamond R) (hball_sub.trans hD0_sub) hSD_u y
        (hy.trans ((hmono_ε.monotone (Nat.sub_le N (k + 1))).trans (hdyadic_le n))), ?_⟩
      obtain ⟨v, w, hvw⟩ := exists_isPaulConcentric (by decide) y 0
      have hvw_d := (isPaulConcentric_def y 0 v w).mp hvw
      refine ⟨v, w, hvw_d.1, hvw_d.2.1, fun b ↦ ?_⟩
      simp only [S, show k ≤ N by omega, ↓reduceIte, show N - k = N - (k + 1) + 1 by omega,
        Function.iterate_succ_apply', Metric.mem_closedBall, dist_zero_right]
      have hstep := norm_playerStep_paulConcentric_fin2 (ε := ε) (ν := ν) hvw b
      rw [sub_zero, sub_zero] at hstep; rw [hstep, T_op_def, T_op_def]
      refine Real.sqrt_le_sqrt ?_; change _ ≤ (r_curr - ν * ε ^ 2) ^ 2 + 2 * ε ^ 2
      have hr_ge : 2 * ν * ε ^ 2 ≤ r_curr := by
        simpa [r_curr] using h2ν_ε.trans (hmono_ε.monotone (Nat.zero_le (N - (k + 1))))
      have h1 : -(r_curr - ν * ε ^ 2) ≤ ‖y‖ - ν * ε ^ 2 := by linarith [norm_nonneg y]
      have h2 : ‖y‖ - ν * ε ^ 2 ≤ r_curr - ν * ε ^ 2 := by linarith
      nlinarith
    · exact hy.elim
  rw [gameValue_def]
  exact le_gameValueRounds_of_paul_invariant hν.le (by decide) hloc_ψ hloc_u0 hε_pos.le S hS0
    hS_step N x (by
      simp only [S, le_rfl, ↓reduceIte, Nat.sub_self, Function.iterate_zero_apply,
        Metric.mem_closedBall, dist_zero_right]
      exact le_max_left ‖x‖ (ν⁻¹ / 2))

/-! #### Cases 1.3 & 3.2: Carol's Corner Moving-Circle Bound (`R ≥ √2 ν⁻¹`) -/

private lemma corner_pocket_sq_gap {a b : ℝ} (ha : 0 < a) (hb_lo : 0 < b) (hb_hi : 30 * b ≤ a) :
    (Real.sqrt 2 * a - (3 / 2) * b) ^ 2 + 4 * b ^ 2 ≤ 2 * (a - b) ^ 2 := by
  have hsqrt_lo := sqrt_two_bounds.1
  have hsq2 : (Real.sqrt 2 * a) ^ 2 = 2 * a ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
  have hid1 : (Real.sqrt 2 * a - (3 / 2) * b) ^ 2 + 4 * b ^ 2 =
      2 * a ^ 2 - 3 * Real.sqrt 2 * a * b + (25 / 4) * b ^ 2 := by linear_combination hsq2
  have hid2 : 2 * (a - b) ^ 2 = 2 * a ^ 2 - 4 * a * b + 2 * b ^ 2 := by ring
  have hprod : 21 / 5 * a * b ≤ 3 * Real.sqrt 2 * a * b := by nlinarith [mul_pos ha hb_lo]
  have hbb : (17 / 4) * b ^ 2 ≤ (1 / 5) * a * b := by nlinarith
  linarith

private lemma axis_step_bounds {e w w' : EuclideanSpace ℝ (Fin 2)} (he : isAxialUnit e)
    {δ_step : ℝ} (hstep_le : ‖w' - w‖ ≤ δ_step) :
    |⟪w', e⟫ - ⟪w, e⟫| ≤ δ_step ∧ |⟪w', perp2 e⟫ - ⟪w, perp2 e⟫| ≤ δ_step := by
  have he_norm : ‖e‖ = 1 := axial_norm he; refine ⟨?_, ?_⟩
  · rw [← inner_sub_left]
    exact (abs_real_inner_le_norm (w' - w) e).trans (by rw [he_norm, mul_one]; exact hstep_le)
  · rw [← inner_sub_left]
    exact (abs_real_inner_le_norm (w' - w) (perp2 e)).trans
      (by rw [norm_perp2, he_norm, mul_one]; exact hstep_le)

private lemma perp_step_abs_le {e w w' : EuclideanSpace ℝ (Fin 2)} {δ_step : ℝ}
    (hdp : |⟪w', perp2 e⟫ - ⟪w, perp2 e⟫| ≤ δ_step) :
    |⟪w', perp2 e⟫| ≤ |⟪w, perp2 e⟫| + δ_step := by
  have := abs_add_le ⟪w, perp2 e⟫ (⟪w', perp2 e⟫ - ⟪w, perp2 e⟫)
  rw [add_sub_cancel] at this; linarith [(abs_le.mp hdp).2]

private lemma corner_pocket_step_invariant {ν R s δ₁ δ₂ δ_step y_c_curr y_c_next : ℝ}
    (hν : 0 < ν) (hR_eq : R = s + Real.sqrt 2 * ν⁻¹) (hs_nn : 0 ≤ s)
    (hδ₁_pos : 0 < δ₁) (hδ₁_ν : 30 * δ₁ ≤ ν⁻¹)
    (hδ₂_pos : 0 < δ₂) (hδ₂_δ₁ : 16 * δ₂ ≤ δ₁) (hδ_step_def : δ_step = δ₁ / 16)
    (hyc_ge : s + 2 * δ₁ ≤ y_c_curr) (hyc_diff : 0 ≤ y_c_next - y_c_curr)
    (hyc_step : y_c_next - y_c_curr ≤ δ_step)
    {e w w' : EuclideanSpace ℝ (Fin 2)} (he : isAxialUnit e)
    (hw_cone : |⟪w, perp2 e⟫| + s ≤ ⟪w, e⟫) (hw_yc : y_c_curr ≤ ⟪w, e⟫)
    (hw_l1 : |w 0| + |w 1| ≤ R + 2 * δ₂) (hstep_le : ‖w' - w‖ ≤ δ_step)
    (hw'_l1 : |w' 0| + |w' 1| ≤ R + 2 * δ₂) (hw'_dist : ν⁻¹ - δ₁ < ‖w' - y_c_next • e‖) :
    |⟪w', perp2 e⟫| + s ≤ ⟪w', e⟫ ∧ y_c_next ≤ ⟪w', e⟫ := by
  have hν_inv : 0 < ν⁻¹ := inv_pos.mpr hν
  have hsqrt_hi : Real.sqrt 2 < 3 / 2 := sqrt_two_bounds.2
  obtain ⟨hde, hdp⟩ := axis_step_bounds he hstep_le
  have hw_perp_bd : 2 * |⟪w, perp2 e⟫| ≤ Real.sqrt 2 * ν⁻¹ + 2 * δ₂ := by
    have h1 := axial_l1 he w; rw [abs_of_nonneg ((by linarith : 0 ≤ y_c_curr).trans hw_yc)] at h1
    linarith
  have hw'_perp_bd : |⟪w', perp2 e⟫| ≤ (4 / 5) * ν⁻¹ := by
    have h1 := perp_step_abs_le hdp
    nlinarith [mul_le_mul_of_nonneg_right hsqrt_hi.le hν_inv.le]
  have hyc_next : y_c_next ≤ ⟪w', e⟫ := by
    by_contra! hlt
    have habs_e : |⟪w', e⟫ - y_c_next| ≤ (1 / 5) * ν⁻¹ := by
      rw [abs_of_neg (sub_neg.mpr hlt)]; linarith [(abs_le.mp hde).1]
    have hp2 : ⟪w', perp2 e⟫ ^ 2 ≤ ((4 / 5) * ν⁻¹) ^ 2 := by
      rw [← sq_abs ⟪w', perp2 e⟫]; exact pow_le_pow_left₀ (abs_nonneg _) hw'_perp_bd 2
    have he2 : (⟪w', e⟫ - y_c_next) ^ 2 ≤ ((1 / 5) * ν⁻¹) ^ 2 := by
      rw [← sq_abs (⟪w', e⟫ - y_c_next)]; exact pow_le_pow_left₀ (abs_nonneg _) habs_e 2
    have hsq_ub : ‖w' - y_c_next • e‖ ^ 2 ≤ (17 / 25) * (ν⁻¹) ^ 2 := by
      rw [axial_norm_sub_sq he w' y_c_next]; nlinarith
    have hsq_lb : (29 / 30 * ν⁻¹) ^ 2 < ‖w' - y_c_next • e‖ ^ 2 :=
      pow_lt_pow_left₀ ((by linarith : 29 / 30 * ν⁻¹ ≤ ν⁻¹ - δ₁).trans_lt hw'_dist)
        (by positivity) two_ne_zero
    nlinarith [sq_pos_of_pos hν_inv]
  refine ⟨?_, hyc_next⟩
  by_contra! hlt_cone
  set u := |⟪w', perp2 e⟫|
  have hyc1_ge : s + 2 * δ₁ ≤ y_c_next := by linarith
  have hsq_sum : (ν⁻¹ - δ₁) ^ 2 < u ^ 2 + (u - 2 * δ₁) ^ 2 := by
    have h1 := pow_lt_pow_left₀ hw'_dist (by linarith) two_ne_zero
    rw [axial_norm_sub_sq he w' y_c_next, ← sq_abs ⟪w', perp2 e⟫] at h1
    have h3 : (⟪w', e⟫ - y_c_next) ^ 2 ≤ (u - 2 * δ₁) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr hyc_next) (by linarith) 2
    linarith
  have h2u_gt : Real.sqrt 2 * ν⁻¹ + δ₁ / 2 < 2 * u := by
    by_contra! h2u_le
    have hbd_2u : (2 * u - 2 * δ₁) ^ 2 ≤ (Real.sqrt 2 * ν⁻¹ - (3 / 2) * δ₁) ^ 2 :=
      pow_le_pow_left₀ (by linarith [sub_nonneg.mpr hyc_next]) (by linarith) 2
    linarith [corner_pocket_sq_gap hν_inv hδ₁_pos hδ₁_ν,
      show 2 * (u ^ 2 + (u - 2 * δ₁) ^ 2) = (2 * u - 2 * δ₁) ^ 2 + 4 * δ₁ ^ 2 by ring]
  have hu_step := perp_step_abs_le hdp
  have hwe'_lb : u + s - 2 * δ_step ≤ ⟪w', e⟫ := by
    linarith [(abs_le.mp hde).1, abs_nonneg ⟪w, perp2 e⟫]
  have hl1_w' : ⟪w', e⟫ + u = |w' 0| + |w' 1| := by
    have h1 := axial_l1 he w'
    rwa [abs_of_nonneg ((by positivity : 0 ≤ s + 2 * δ₁).trans (hyc1_ge.trans hyc_next))] at h1
  exact absurd hw'_l1 (not_le.mpr (by linarith))

private lemma ceil_step_lt_numRounds {r span t ε : ℝ} (hr : 0 < r) (hs : 0 ≤ span)
    (hε : 0 < ε) (hrε : r * ε ^ 2 ≤ 1) (ht : (span + 1) / r < t) :
    Nat.ceil (span / (r * ε ^ 2)) + 1 ≤ numRounds t ε := by
  have hpos_re : 0 < r * ε ^ 2 := mul_pos hr (sq_pos_of_pos hε)
  have hM_lt := Nat.ceil_lt_add_one (div_nonneg hs hpos_re.le)
  have h1 : 1 ≤ 1 / (r * ε ^ 2) := (one_le_div hpos_re).mpr hrε
  have h3 : span / (r * ε ^ 2) + 1 / (r * ε ^ 2) < t / ε ^ 2 := by
    rw [← add_div, show (span + 1) / (r * ε ^ 2) = ((span + 1) / r) / ε ^ 2 by ring]
    exact div_lt_div_of_pos_right ht (sq_pos_of_pos hε)
  have hN_ge : t / ε ^ 2 ≤ (numRounds t ε : ℝ) := by rw [numRounds_def]; exact Nat.le_ceil _
  exact Nat.succ_le_of_lt (Nat.cast_lt.mp (hM_lt.trans (by linarith)))

private lemma squareBoxes_carol_corner_bound {ν R : ℝ} (hν : 0 < ν)
    (hR : Real.sqrt 2 * ν⁻¹ ≤ R) (u0 : EuclideanSpace ℝ (Fin 2) → ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx_cl : |x 0| + |x 1| ≤ R)
    (hx_not : x ∉ closure (squareBoxesAsymptotic ν (squareDiamond R))) :
    ∃ τ > 0, ∃ c > 0, ∃ ε₀ > 0, ∀ t > τ, ∀ ε ∈ Ioo 0 ε₀,
      gameValue ν (signedDistPlateau (-1) ∅) (signedDistPlateau (-1) (squareDiamond R))
        u0 0 x t ε ≤ -c := by
  set s : ℝ := R - Real.sqrt 2 * ν⁻¹; have hs_nn : 0 ≤ s := sub_nonneg.mpr hR
  obtain ⟨e, he, hx_cone, hx_dist⟩ :=
    corner_pocket_of_notMem_closure_asymptotic hν hR hx_cl hx_not
  have he_norm : ‖e‖ = 1 := axial_norm he
  set η : ℝ := ‖x - s • e‖ - ν⁻¹; have hη_pos : 0 < η := sub_pos.mpr hx_dist
  set δ₁ : ℝ := min (η / 4) (ν⁻¹ / 30)
  have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
  have hδ₁_η : 4 * δ₁ ≤ η := by linarith [min_le_left (η / 4) (ν⁻¹ / 30)]
  have hδ₁_ν : 30 * δ₁ ≤ ν⁻¹ := by linarith [min_le_right (η / 4) (ν⁻¹ / 30)]
  set δ₂ : ℝ := min (1 / 2) (δ₁ / 16)
  have hδ₂_pos : 0 < δ₂ := lt_min (by norm_num) (by positivity)
  have hδ₂_1 : δ₂ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδ₂_δ₁ : 16 * δ₂ ≤ δ₁ := by linarith [min_le_right (1 / 2) (δ₁ / 16)]
  set δ_step : ℝ := δ₁ / 16; have hδ_step_pos : 0 < δ_step := by positivity
  obtain ⟨ε_pmds, hε_pmds, hpmds⟩ := carol_pmds_one_step hν hδ₁_pos
  set rate : ℝ := (δ₁ / 2) * ν ^ 2; have hrate_pos : 0 < rate := by positivity
  set y₀ : ℝ := s + 2 * δ₁; set span : ℝ := max 1 (R + 2 * δ₂ - y₀ + 1)
  have hspan_pos : 0 < span := lt_of_lt_of_le one_pos (le_max_left _ _)
  set ε₀ : ℝ := min (min ε_pmds 1)
    (min (δ_step / (Real.sqrt 2 + ν + 1)) (Real.sqrt (min 1 δ_step / rate)))
  have hε₀_pos : 0 < ε₀ := lt_min (lt_min hε_pmds one_pos)
    (lt_min (by positivity) (Real.sqrt_pos.mpr (div_pos (lt_min one_pos hδ_step_pos) hrate_pos)))
  refine ⟨(span + 1) / rate, by positivity, δ₂, hδ₂_pos, ε₀, hε₀_pos, fun t ht ε hε ↦ ?_⟩
  have hε_p : ε ∈ Ioo 0 ε_pmds :=
    ⟨hε.1, hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hε_1 : ε ≤ 1 := hε.2.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_st : ε ≤ δ_step / (Real.sqrt 2 + ν + 1) :=
    hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrate_ε : rate * ε ^ 2 ≤ min 1 δ_step := by
    have hsq : ε ^ 2 ≤ min 1 δ_step / rate :=
      (pow_le_pow_left₀ hε.1.le (hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
        2).trans_eq (Real.sq_sqrt (by positivity))
    exact (mul_le_mul_of_nonneg_left hsq hrate_pos.le).trans_eq (mul_div_cancel₀ _ hrate_pos.ne')
  let y_c : ℕ → ℝ := fun n ↦ y₀ + (n : ℝ) * (rate * ε ^ 2)
  let W : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun n ↦
    {w | |⟪w, perp2 e⟫| + s ≤ ⟪w, e⟫ ∧ y_c n ≤ ⟪w, e⟫ ∧
      |w 0| + |w 1| ≤ R + 2 * δ₂ ∧ ν⁻¹ - δ₁ < ‖w - (y_c n) • e‖}
  set M : ℕ := Nat.ceil (span / (rate * ε ^ 2))
  have hWM : ∀ n ≥ M, W n = ∅ := fun n hn ↦ by
    ext w; simp only [W, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro _ hyc hl1 _
    have hM_ge : span ≤ (M : ℝ) * (rate * ε ^ 2) :=
      (div_le_iff₀ (mul_pos hrate_pos (sq_pos_of_pos hε.1))).mp (Nat.le_ceil _)
    have hn_ge := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
      (by positivity : 0 ≤ rate * ε ^ 2)
    have hwe_le : ⟪w, e⟫ ≤ |w 0| + |w 1| := by
      rw [← axial_l1 he w]; linarith [le_abs_self ⟪w, e⟫, abs_nonneg ⟪w, perp2 e⟫]
    dsimp only [y_c] at hyc; linarith [le_max_right 1 (R + 2 * δ₂ - y₀ + 1)]
  have hW_step : ∀ n < M, ∀ w ∈ W n,
      signedDistPlateau (-1) (squareDiamond R) w ≤ -δ₂ ∨
      ∀ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (u_d : EuclideanSpace ℝ (Fin 2)),
        Orthonormal ℝ v → ‖u_d‖ = 1 → ∃ b : Fin 1 → Bool, w + playerStep ε ν v u_d b ∈
          W (n + 1) ∪ {z | signedDistPlateau (-1) (squareDiamond R) z ≤ -δ₂} := by
    intro n _ w ⟨hw_cone, hw_yc, hw_l1, hw_dist⟩; refine Or.inr fun v u_d hv hu_d ↦ ?_
    have hyc_step_eq : y_c (n + 1) - y_c n = (δ₁ / 2) * ν ^ 2 * ε ^ 2 := by
      dsimp only [y_c, rate]; push_cast; ring
    have hzz' : ‖(y_c (n + 1)) • e - (y_c n) • e‖ ≤ (δ₁ / 2) * ν ^ 2 * ε ^ 2 := by
      rw [← sub_smul, norm_smul, he_norm, mul_one, Real.norm_eq_abs, hyc_step_eq,
        abs_of_nonneg (by positivity)]
    obtain ⟨b, hb⟩ := hpmds ε hε_p w ((y_c n) • e) ((y_c (n + 1)) • e) v u_d hv hu_d hzz'
      (by simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hw_dist)
    set w' := w + playerStep ε ν v u_d b
    have hw'_dist : ν⁻¹ - δ₁ < ‖w' - (y_c (n + 1)) • e‖ := by
      simpa [w', Metric.mem_closedBall, dist_eq_norm, not_le] using hb
    refine ⟨b, ?_⟩; rcases lt_or_ge (R + 2 * δ₂) (|w' 0| + |w' 1|) with hl1_out | hl1_in
    · exact Or.inr (psiPlus_le_neg_of_l1_gt hδ₂_pos hδ₂_1 hl1_out)
    · have hinv := corner_pocket_step_invariant hν (show R = s + Real.sqrt 2 * ν⁻¹ by
          dsimp only [s]; ring) hs_nn hδ₁_pos hδ₁_ν hδ₂_pos hδ₂_δ₁ rfl
        (by dsimp only [y_c, y₀]; linarith [show 0 ≤ (n : ℝ) * (rate * ε ^ 2) by positivity])
        (by rw [hyc_step_eq]; positivity)
        ((show y_c (n + 1) - y_c n = rate * ε ^ 2 by dsimp only [y_c]; push_cast; ring) ▸
          hrate_ε.trans (min_le_right 1 δ_step))
        he hw_cone hw_yc hw_l1
        (by simpa [w'] using step_norm_le_of_small hν hε.1 hε_1 hε_st hv hu_d b)
        hl1_in hw'_dist
      exact Or.inl ⟨hinv.1, hinv.2, hl1_in, hw'_dist⟩
  have hx_W0 : x ∈ W 0 := by
    refine ⟨hx_cone.le, ?_, hx_cl.trans (by linarith), ?_⟩
    · simp only [y_c, Nat.cast_zero, zero_mul, add_zero, y₀]; by_contra! hlt
      have hsq : ‖x - s • e‖ ^ 2 < 8 * δ₁ ^ 2 := by
        rw [axial_norm_sub_sq he x s, ← sq_abs ⟪x, perp2 e⟫]
        have h1 :=
          pow_lt_pow_left₀ (by linarith : |⟪x, perp2 e⟫| < 2 * δ₁) (abs_nonneg _) two_ne_zero
        have h2 := pow_lt_pow_left₀ (by linarith [abs_nonneg ⟪x, perp2 e⟫] : ⟪x, e⟫ - s < 2 * δ₁)
          (by linarith [abs_nonneg ⟪x, perp2 e⟫]) two_ne_zero
        linarith
      nlinarith [pow_lt_pow_left₀ hx_dist (inv_pos.mpr hν).le two_ne_zero]
    · simp only [y_c, Nat.cast_zero, zero_mul, add_zero, y₀]
      have h1 := norm_add_le (x - (s + 2 * δ₁) • e) ((s + 2 * δ₁) • e - s • e)
      rw [show (x - (s + 2 * δ₁) • e) + ((s + 2 * δ₁) • e - s • e) = x - s • e by abel] at h1
      have h2 : ‖(s + 2 * δ₁) • e - s • e‖ = 2 * δ₁ := by
        rw [← sub_smul, add_sub_cancel_left, norm_smul, he_norm, mul_one,
          Real.norm_of_nonneg (by positivity)]
      dsimp only [η] at hδ₁_η; linarith
  rw [gameValue_def]
  exact carol_finite_horizon_quit_bound hν.le u0 (fun y ↦ by simp [hδ₂_1]) W M hWM hW_step
    (ceil_step_lt_numRounds hrate_pos hspan_pos.le hε.1 (hrate_ε.trans (min_le_left _ _)) ht)
    (Or.inl hx_W0)

/-! #### Case 2: Carol's `0`-Concentric + Quadrant Moving-Circle Bound (`R < √2 ν⁻¹`) -/

private lemma small_quadrant_step_invariant {ν R δ₀ r_c δ₂ δ_step y_c_curr y_c_next : ℝ}
    (_hν : 0 < ν) (hR_eq : R = Real.sqrt 2 * (ν⁻¹ - 4 * δ₀)) (hrc_eq : r_c = ν⁻¹ - 2 * δ₀)
    (hδ₀_pos : 0 < δ₀) (hrc_pos : 0 < r_c) (hrc_gt : 2 * δ₀ < r_c)
    (hδ₂_pos : 0 < δ₂) (hδ₂_δ₀ : 8 * δ₂ ≤ δ₀) (hδ_step_def : δ_step = δ₀ / 8)
    (hyc_nn : 0 ≤ y_c_curr) (hyc_diff : 0 ≤ y_c_next - y_c_curr)
    (hyc_step : y_c_next - y_c_curr ≤ δ_step)
    {e w w' : EuclideanSpace ℝ (Fin 2)} (he : isAxialUnit e)
    (hw_cone : |⟪w, perp2 e⟫| ≤ ⟪w, e⟫) (hw_yc : y_c_curr ≤ ⟪w, e⟫)
    (hw_l1 : |w 0| + |w 1| ≤ R + 2 * δ₂) (hstep_le : ‖w' - w‖ ≤ δ_step)
    (hw'_l1 : |w' 0| + |w' 1| ≤ R + 2 * δ₂) (hw'_dist : r_c < ‖w' - y_c_next • e‖) :
    |⟪w', perp2 e⟫| ≤ ⟪w', e⟫ ∧ y_c_next ≤ ⟪w', e⟫ := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt_gt1 := sqrt_two_gt_one; have hsqrt_lt := sqrt_two_bounds.2
  obtain ⟨hde, hdp⟩ := axis_step_bounds he hstep_le
  have hw_perp_bd : 2 * |⟪w, perp2 e⟫| ≤ Real.sqrt 2 * r_c := by
    have h1 := axial_l1 he w; rw [abs_of_nonneg (hyc_nn.trans hw_yc)] at h1
    rw [hR_eq, hrc_eq] at *; nlinarith [show 2 * δ₀ ≤ 2 * Real.sqrt 2 * δ₀ by nlinarith]
  have hw'_perp_bd : |⟪w', perp2 e⟫| ≤ (13 / 16) * r_c := by
    have h1 := perp_step_abs_le hdp
    nlinarith [mul_le_mul_of_nonneg_right hsqrt_lt.le hrc_pos.le]
  have hyc_next : y_c_next ≤ ⟪w', e⟫ := by
    by_contra! hlt
    have habs_e : |⟪w', e⟫ - y_c_next| ≤ (2 / 16) * r_c := by
      rw [abs_of_neg (sub_neg.mpr hlt)]; linarith [(abs_le.mp hde).1]
    have hp2 : ⟪w', perp2 e⟫ ^ 2 ≤ ((13 / 16) * r_c) ^ 2 := by
      rw [← sq_abs ⟪w', perp2 e⟫]; exact pow_le_pow_left₀ (abs_nonneg _) hw'_perp_bd 2
    have he2 : (⟪w', e⟫ - y_c_next) ^ 2 ≤ ((2 / 16) * r_c) ^ 2 := by
      rw [← sq_abs (⟪w', e⟫ - y_c_next)]; exact pow_le_pow_left₀ (abs_nonneg _) habs_e 2
    have hsq_ub : ‖w' - y_c_next • e‖ ^ 2 ≤ (173 / 256) * r_c ^ 2 := by
      rw [axial_norm_sub_sq he w' y_c_next]; nlinarith
    nlinarith [pow_lt_pow_left₀ hw'_dist hrc_pos.le two_ne_zero, sq_pos_of_pos hrc_pos]
  refine ⟨?_, hyc_next⟩
  by_contra! hlt_cone
  set u := |⟪w', perp2 e⟫|; have hyc1_nn : 0 ≤ y_c_next := by linarith
  have hsq_2u : r_c ^ 2 < 2 * u ^ 2 := by
    have h1 := pow_lt_pow_left₀ hw'_dist hrc_pos.le two_ne_zero
    rw [axial_norm_sub_sq he w' y_c_next, ← sq_abs ⟪w', perp2 e⟫] at h1
    have h3 := pow_le_pow_left₀ (sub_nonneg.mpr hyc_next) (by linarith : ⟪w', e⟫ - y_c_next ≤ u) 2
    linarith
  have hrc_lt_u : r_c < Real.sqrt 2 * u :=
    (sq_lt_sq₀ hrc_pos.le (by positivity)).mp (by rwa [mul_pow, Real.sq_sqrt zero_le_two])
  have h2u_gt : R + 2 * δ₀ < 2 * u := by
    have hmul := mul_lt_mul_of_pos_left hrc_lt_u hsqrt_pos
    rw [← mul_assoc, Real.mul_self_sqrt zero_le_two] at hmul; rw [hR_eq, hrc_eq] at *
    nlinarith [show 2 * δ₀ ≤ 2 * Real.sqrt 2 * δ₀ by nlinarith]
  have hu_step := perp_step_abs_le hdp
  have hwe'_lb : u - 2 * δ_step ≤ ⟪w', e⟫ := by
    linarith [(abs_le.mp hde).1, abs_nonneg ⟪w, perp2 e⟫]
  have hl1_w' : ⟪w', e⟫ + u = |w' 0| + |w' 1| := by
    have h1 := axial_l1 he w'; rwa [abs_of_nonneg (hyc1_nn.trans hyc_next)] at h1
  exact absurd hw'_l1 (not_le.mpr (by linarith))

private lemma squareBoxes_carol_small_bound {ν R : ℝ} (hν : 0 < ν) (hR0 : 0 < R)
    (hR : R < Real.sqrt 2 * ν⁻¹) (u0 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ τ > 0, ∃ c > 0, ∃ ε₀ > 0, ∀ t > τ, ∀ ε ∈ Ioo 0 ε₀,
      gameValue ν (signedDistPlateau (-1) ∅) (signedDistPlateau (-1) (squareDiamond R))
        u0 0 x t ε ≤ -c := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  set gap : ℝ := ν⁻¹ - R / Real.sqrt 2
  have hgap_pos : 0 < gap := sub_pos.mpr ((div_lt_iff₀' hsqrt_pos).mpr hR)
  set δ₀ : ℝ := gap / 4; have hδ₀_pos : 0 < δ₀ := by positivity
  have hR_eq : R = Real.sqrt 2 * (ν⁻¹ - 4 * δ₀) := by
    have hmul := div_mul_cancel₀ R hsqrt_pos.ne'; dsimp only [δ₀, gap]; linarith
  have h4δ₀_lt : 0 < ν⁻¹ - 4 * δ₀ := pos_of_mul_pos_right (hR_eq ▸ hR0) hsqrt_pos.le
  set r_c : ℝ := ν⁻¹ - 2 * δ₀; have hrc_gt : 2 * δ₀ < r_c := by dsimp only [r_c]; linarith
  have hrc_pos : 0 < r_c := (by positivity : 0 < 2 * δ₀).trans hrc_gt
  set δ₂ : ℝ := min (1 / 2) (δ₀ / 8)
  have hδ₂_pos : 0 < δ₂ := lt_min (by norm_num) (by positivity)
  have hδ₂_1 : δ₂ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδ₂_δ₀ : 8 * δ₂ ≤ δ₀ := by linarith [min_le_right (1 / 2) (δ₀ / 8)]
  set δ_step : ℝ := δ₀ / 8; have hδ_step_pos : 0 < δ_step := by positivity
  obtain ⟨ε_1109, hε_1109, τ₁, hτ₁_pos, h1109⟩ := lem_1109 hν hδ₀_pos (by linarith : δ₀ ≤ ν⁻¹)
  obtain ⟨ε_pmds, hε_pmds, hpmds⟩ := carol_pmds_one_step hν (by positivity : 0 < 2 * δ₀)
  set rate₂ : ℝ := δ₀ * ν ^ 2; have hrate₂_pos : 0 < rate₂ := by positivity
  set span₂ : ℝ := R + 2 * δ₂ + 1; have hspan₂_pos : 0 < span₂ := by positivity
  set τ : ℝ := (τ₁ + 3) + (span₂ + 1) / rate₂
  set ε₀ : ℝ := min (min (min ε_1109 ε_pmds) (min 1 (Real.sqrt 2 * ν⁻¹)))
    (min (δ_step / (Real.sqrt 2 + ν + 1))
      (min (Real.sqrt ((ν⁻¹ - δ₀) / (2 * ν))) (Real.sqrt (min 1 δ_step / rate₂))))
  have hε₀_pos : 0 < ε₀ :=
    lt_min (lt_min (lt_min hε_1109 hε_pmds) (lt_min one_pos (by positivity)))
      (lt_min (by positivity) (lt_min (Real.sqrt_pos.mpr (div_pos (by linarith) (by positivity)))
        (Real.sqrt_pos.mpr (div_pos (lt_min one_pos hδ_step_pos) hrate₂_pos))))
  refine ⟨τ, by positivity, δ₂, hδ₂_pos, ε₀, hε₀_pos, fun t ht ε hε ↦ ?_⟩
  have hε_l1 : ε ∈ Ioo 0 ε_1109 := ⟨hε.1,
    hε.2.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))⟩
  have hε_p : ε ∈ Ioo 0 ε_pmds := ⟨hε.1,
    hε.2.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))⟩
  have hε_1 : ε ≤ 1 :=
    hε.2.le.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hε_bd : ε ≤ Real.sqrt 2 * ν⁻¹ :=
    hε.2.le.trans (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hε_st : ε ≤ δ_step / (Real.sqrt 2 + ν + 1) :=
    hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hν_ε_lt : ν * ε ^ 2 < ν⁻¹ - δ₀ := by
    have hsq : ε ^ 2 ≤ (ν⁻¹ - δ₀) / (2 * ν) := (pow_le_pow_left₀ hε.1.le (hε.2.le.trans
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))) 2).trans_eq
      (Real.sq_sqrt (div_nonneg (by linarith) (by positivity)))
    have hmul : ν * ε ^ 2 ≤ (ν⁻¹ - δ₀) / 2 :=
      (mul_le_mul_of_nonneg_left hsq hν.le).trans_eq (by field_simp [hν.ne'])
    linarith [half_lt_self (by linarith : 0 < ν⁻¹ - δ₀)]
  have hrate₂_ε : rate₂ * ε ^ 2 ≤ min 1 δ_step := by
    have hsq : ε ^ 2 ≤ min 1 δ_step / rate₂ := (pow_le_pow_left₀ hε.1.le (hε.2.le.trans
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))) 2).trans_eq
      (Real.sq_sqrt (by positivity))
    exact (mul_le_mul_of_nonneg_left hsq hrate₂_pos.le).trans_eq
      (mul_div_cancel₀ _ hrate₂_pos.ne')
  set M₁ : ℕ := Nat.ceil ((τ₁ + 1) / ε ^ 2); set M₂ : ℕ := Nat.ceil (span₂ / (rate₂ * ε ^ 2))
  let r_seq : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | k + 1 => (T_op ν (ε ^ 2))^[k] (ν * ε ^ 2)
  have hr_M₁ : ν⁻¹ - δ₀ ≤ r_seq (M₁ + 1) := by
    change ν⁻¹ - δ₀ ≤ (T_op ν (ε ^ 2))^[M₁] (ν * ε ^ 2); by_contra! hlt
    obtain ⟨_, hmono⟩ := T_op_iterate_lt_monotone hν hε.1 le_rfl
      (hν_ε_lt.trans (by linarith [sq_pos_of_pos hε.1, mul_pos hν (sq_pos_of_pos hε.1)]))
    have hcard : M₁ + 1 ≤ {n : ℕ | (T_op ν (ε ^ 2))^[n] (ν * ε ^ 2) < ν⁻¹ - δ₀}.ncard := by
      have h := Set.ncard_le_ncard (fun k hk ↦ (hmono.monotone (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hk))).trans_lt hlt : (Finset.range (M₁ + 1) : Set ℕ) ⊆ _)
        (finite_exitSet hν hε.1 (ν * ε ^ 2)
          (by linarith [sq_pos_of_pos hε.1, mul_pos hν (sq_pos_of_pos hε.1)]))
      rwa [Set.ncard_coe_finset, Finset.card_range] at h
    have hexit_ge : ε ^ 2 * ((M₁ + 1 : ℕ) : ℝ) ≤ exitTime ν ε (ν * ε ^ 2) (ν⁻¹ - δ₀) := by
      rw [exitTime_eq_ncard]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (sq_nonneg ε)
    have hexit_le := h1109 ε hε_l1 (ν * ε ^ 2) ⟨by positivity, hν_ε_lt.le⟩
    have hM₁_ge := (div_le_iff₀ (sq_pos_of_pos hε.1)).mp (Nat.le_ceil ((τ₁ + 1) / ε ^ 2))
    push_cast at hexit_ge; nlinarith [sq_pos_of_pos hε.1]
  let y_c : ℕ → ℝ := fun m ↦ (m : ℝ) * (rate₂ * ε ^ 2)
  let W₂ : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun m ↦
    {w | ∃ e : EuclideanSpace ℝ (Fin 2), isAxialUnit e ∧ |⟪w, perp2 e⟫| ≤ ⟪w, e⟫ ∧
      y_c m ≤ ⟪w, e⟫ ∧ |w 0| + |w 1| ≤ R + 2 * δ₂ ∧ r_c < ‖w - (y_c m) • e‖}
  have hW₂_entry : ∀ w : EuclideanSpace ℝ (Fin 2), ν⁻¹ - δ₀ ≤ ‖w‖ →
      w ∈ W₂ 0 ∪ {z | signedDistPlateau (-1) (squareDiamond R) z ≤ -δ₂} := fun w hw ↦ by
    rcases lt_or_ge (R + 2 * δ₂) (|w 0| + |w 1|) with hl1_out | hl1_in
    · exact Or.inr (psiPlus_le_neg_of_l1_gt hδ₂_pos hδ₂_1 hl1_out)
    · obtain ⟨e, he, hcone⟩ := axial_quadrant_cover w
      exact Or.inl ⟨e, he, hcone, by simp [y_c, (abs_nonneg _).trans hcone], hl1_in, by
        simp only [y_c, Nat.cast_zero, zero_mul, zero_smul, sub_zero]; dsimp only [r_c]; linarith⟩
  have hW₂_empty : ∀ m ≥ M₂, W₂ m = ∅ := fun m hm ↦ by
    ext w; simp only [W₂, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro e he _ hyc hl1 _
    have hM₂_ge := (div_le_iff₀ (mul_pos hrate₂_pos (sq_pos_of_pos hε.1))).mp
      (Nat.le_ceil (span₂ / (rate₂ * ε ^ 2)))
    have hm_ge :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity : 0 ≤ rate₂ * ε ^ 2)
    have hwe_le : ⟪w, e⟫ ≤ |w 0| + |w 1| := by
      rw [← axial_l1 he w]; linarith [le_abs_self ⟪w, e⟫, abs_nonneg ⟪w, perp2 e⟫]
    dsimp only [y_c, span₂] at hyc hM₂_ge; linarith
  have hW₂_step : ∀ m < M₂, ∀ w ∈ W₂ m,
      signedDistPlateau (-1) (squareDiamond R) w ≤ -δ₂ ∨
      ∀ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (u_d : EuclideanSpace ℝ (Fin 2)),
        Orthonormal ℝ v → ‖u_d‖ = 1 → ∃ b : Fin 1 → Bool, w + playerStep ε ν v u_d b ∈
          W₂ (m + 1) ∪ {z | signedDistPlateau (-1) (squareDiamond R) z ≤ -δ₂} := by
    rintro m _ w ⟨e, he, hw_cone, hw_yc, hw_l1, hw_dist⟩; refine Or.inr fun v u_d hv hu_d ↦ ?_
    have hyc_step_eq : y_c (m + 1) - y_c m = (2 * δ₀ / 2) * ν ^ 2 * ε ^ 2 := by
      dsimp only [y_c, rate₂]; push_cast; ring
    have hzz' : ‖(y_c (m + 1)) • e - (y_c m) • e‖ ≤ (2 * δ₀ / 2) * ν ^ 2 * ε ^ 2 := by
      rw [← sub_smul, norm_smul, axial_norm he, mul_one, Real.norm_eq_abs, hyc_step_eq,
        abs_of_nonneg (by positivity)]
    obtain ⟨b, hb⟩ := hpmds ε hε_p w ((y_c m) • e) ((y_c (m + 1)) • e) v u_d hv hu_d hzz'
      (by simpa [r_c, Metric.mem_closedBall, dist_eq_norm, not_le] using hw_dist)
    set w' := w + playerStep ε ν v u_d b
    have hw'_dist : r_c < ‖w' - (y_c (m + 1)) • e‖ := by
      simpa [w', r_c, Metric.mem_closedBall, dist_eq_norm, not_le] using hb
    refine ⟨b, ?_⟩; rcases lt_or_ge (R + 2 * δ₂) (|w' 0| + |w' 1|) with hl1_out | hl1_in
    · exact Or.inr (psiPlus_le_neg_of_l1_gt hδ₂_pos hδ₂_1 hl1_out)
    · have hinv := small_quadrant_step_invariant hν hR_eq rfl hδ₀_pos hrc_pos hrc_gt
        hδ₂_pos hδ₂_δ₀ rfl (by dsimp only [y_c]; positivity) (by rw [hyc_step_eq]; positivity)
        ((show y_c (m + 1) - y_c m = rate₂ * ε ^ 2 by dsimp only [y_c]; push_cast; ring) ▸
          hrate₂_ε.trans (min_le_right 1 δ_step))
        he hw_cone hw_yc hw_l1
        (by simpa [w'] using step_norm_le_of_small hν hε.1 hε_1 hε_st hv hu_d b)
        hl1_in hw'_dist
      exact Or.inl ⟨e, he, hinv.1, hinv.2, hl1_in, hw'_dist⟩
  let W : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun n ↦
    if n < M₁ + 1 then {w | r_seq n ≤ ‖w‖} else W₂ (n - (M₁ + 1))
  set M_tot : ℕ := M₁ + 1 + M₂
  have hWM : ∀ n ≥ M_tot, W n = ∅ := fun n hn ↦ by
    simp only [W, show ¬ (n < M₁ + 1) by omega, ↓reduceIte]; exact hW₂_empty _ (by omega)
  have hε2_two := sq_mul_le_two_of_le hν hε.1.le hε_bd
  have hW_step : ∀ n < M_tot, ∀ w ∈ W n,
      signedDistPlateau (-1) (squareDiamond R) w ≤ -δ₂ ∨
      ∀ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (u_d : EuclideanSpace ℝ (Fin 2)),
        Orthonormal ℝ v → ‖u_d‖ = 1 → ∃ b : Fin 1 → Bool, w + playerStep ε ν v u_d b ∈
          W (n + 1) ∪ {z | signedDistPlateau (-1) (squareDiamond R) z ≤ -δ₂} := by
    intro n hn w hw; by_cases hn1 : n < M₁ + 1
    · simp only [W, hn1, ↓reduceIte, Set.mem_ofPred_eq] at hw
      refine Or.inr fun v u_d hv hu_d ↦ ?_
      obtain ⟨b, hb⟩ := exists_isCarolConcentric w 0 ν ε v u_d
      have hstep := T_op_le_norm_carolConcentric hε.1.le hν.le hv hu_d hb
      rw [sub_zero, sub_zero] at hstep
      have hr_next : r_seq (n + 1) ≤ ‖w + playerStep ε ν v u_d b‖ := by
        rcases n with _ | k
        · exact (T_op_ge_mul_of_sq_le hν.le (sq_nonneg ε) hε2_two ‖w‖).trans hstep
        · have hk_ge : ν * ε ^ 2 ≤ r_seq (k + 1) := by
            rcases k with _ | j
            · exact le_rfl
            · rw [show j + 1 + 1 = j + 2 by omega, show r_seq (j + 2) =
                  T_op ν (ε ^ 2) ((T_op ν (ε ^ 2))^[j] (ν * ε ^ 2)) by
                    simp [r_seq, Function.iterate_succ_apply']]
              exact T_op_ge_mul_of_sq_le hν.le (sq_nonneg ε) hε2_two _
          rw [show k + 1 + 1 = k + 2 by omega, show r_seq (k + 2) =
            T_op ν (ε ^ 2) (r_seq (k + 1)) by simp [r_seq, Function.iterate_succ_apply']]
          exact (T_op_mono (sq_nonneg ε) hk_ge hw).trans hstep
      refine ⟨b, ?_⟩; by_cases hn_next : n + 1 < M₁ + 1
      · simp only [W, hn_next, ↓reduceIte]; exact Or.inl hr_next
      · have heq : n + 1 = M₁ + 1 := by omega
        rw [show W (n + 1) = W₂ 0 by simp [W, heq]]
        exact hW₂_entry _ (hr_M₁.trans (heq ▸ hr_next))
    · simp only [W, hn1, ↓reduceIte] at hw
      rcases hW₂_step (n - (M₁ + 1)) (by omega) w hw with hq | hst
      · exact Or.inl hq
      · refine Or.inr fun v u_d hv hu_d ↦ ?_; obtain ⟨b, hb⟩ := hst v u_d hv hu_d
        exact ⟨b, by simp only [W, show ¬ (n + 1 < M₁ + 1) by omega, ↓reduceIte,
          show n + 1 - (M₁ + 1) = n - (M₁ + 1) + 1 by omega]; exact hb⟩
  have hM_lt_N : M_tot + 1 ≤ numRounds t ε := by
    have hpos_re : 0 < rate₂ * ε ^ 2 := mul_pos hrate₂_pos (sq_pos_of_pos hε.1)
    have hM₁_lt := Nat.ceil_lt_add_one (div_nonneg (by positivity : 0 ≤ τ₁ + 1) (sq_nonneg ε))
    have hM₂_lt := Nat.ceil_lt_add_one (div_nonneg hspan₂_pos.le hpos_re.le)
    have ha1 : 1 ≤ 1 / ε ^ 2 := (one_le_div (sq_pos_of_pos hε.1)).mpr (by nlinarith [hε.1])
    have ha2 : 1 ≤ 1 / (rate₂ * ε ^ 2) :=
      (one_le_div hpos_re).mpr (hrate₂_ε.trans (min_le_left _ _))
    have htau_eq : (τ₁ + 1) / ε ^ 2 + 2 * (1 / ε ^ 2) +
        (span₂ / (rate₂ * ε ^ 2) + 1 / (rate₂ * ε ^ 2)) = τ / ε ^ 2 := by
      dsimp only [τ]; field_simp [hrate₂_pos.ne', hε.1.ne']; ring
    have hcast : (M_tot : ℝ) = (M₁ : ℝ) + 1 + (M₂ : ℝ) := by dsimp only [M_tot]; push_cast; ring
    have hMtot_lt : (M_tot : ℝ) < τ / ε ^ 2 := by linarith
    have hN_ge : t / ε ^ 2 ≤ (numRounds t ε : ℝ) := by rw [numRounds_def]; exact Nat.le_ceil _
    exact Nat.succ_le_of_lt (Nat.cast_lt.mp
      (hMtot_lt.trans ((div_lt_div_of_pos_right ht (sq_pos_of_pos hε.1)).trans_le hN_ge)))
  rw [gameValue_def]
  exact carol_finite_horizon_quit_bound hν.le u0 (fun y ↦ by simp [hδ₂_1])
    W M_tot hWM hW_step hM_lt_N (Or.inl (by simp [W, r_seq]))

/-! #### Case 3.3: Paul's Interior Moving-Circle Bound (`R > √2 ν⁻¹`) -/

private lemma squareBoxes_paul_large_bound {ν R δ : ℝ} (hν : 0 < ν)
    (hR : Real.sqrt 2 * ν⁻¹ < R) (hδ : 0 < δ) {zHat : EuclideanSpace ℝ (Fin 2)}
    {D0 : Set (EuclideanSpace ℝ (Fin 2))} (hball_D0 : Metric.ball zHat (ν⁻¹ + δ) ⊆ D0)
    (hD0_sub : D0 ⊆ squareDiamond R) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ squareBoxesAsymptotic ν (squareDiamond R)) :
    ∃ τ > 0, ∃ c > 0, ∃ ε₀ > 0, ∀ t > τ, ∀ ε ∈ Ioo 0 ε₀,
      c ≤ gameValue ν (signedDistPlateau (-1) ∅) (signedDistPlateau (-1) (squareDiamond R))
        (signedDistPlateau (-1) D0) 0 x t ε := by
  set s : ℝ := R - Real.sqrt 2 * ν⁻¹; have hs_pos : 0 < s := sub_pos.mpr hR
  obtain ⟨z_star, hx_zstar, hzstar_sub⟩ := mem_squareBoxesAsymptotic_iff.mp hx
  have hx_dist : ‖x - z_star‖ < ν⁻¹ := by simpa [Metric.mem_ball, dist_eq_norm] using hx_zstar
  have hzstar_l1 : |z_star 0| + |z_star 1| ≤ s := by
    have := (ball_subset_squareDiamond_iff (inv_pos.mpr hν)).mp hzstar_sub
    dsimp only [s]; linarith
  have hzHat_l1 : |zHat 0| + |zHat 1| ≤ s - Real.sqrt 2 * δ := by
    have := (ball_subset_squareDiamond_iff (by positivity : 0 < ν⁻¹ + δ)).mp
      (hball_D0.trans hD0_sub)
    dsimp only [s]; linarith
  set η_z : ℝ := min (1 / 2) ((ν⁻¹ - ‖x - z_star‖) / (2 * (‖z_star‖ + 1)))
  have hη_pos : 0 < η_z := lt_min (by norm_num) (div_pos (sub_pos.mpr hx_dist) (by positivity))
  have hη_le : η_z ≤ 1 / 2 := min_le_left _ _
  let z₀ : EuclideanSpace ℝ (Fin 2) := (1 - η_z) • z_star
  have hz₀_l1 : |z₀ 0| + |z₀ 1| ≤ (1 - η_z) * s := by
    simp only [z₀, PiLp.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ 1 - η_z)]
    nlinarith [mul_le_mul_of_nonneg_left hzstar_l1 (by linarith : 0 ≤ 1 - η_z)]
  have hx_z₀ : ‖x - z₀‖ < ν⁻¹ := by
    rw [show x - z₀ = (x - z_star) + η_z • z_star by dsimp only [z₀]; module]
    have h1 : η_z * (‖z_star‖ + 1) ≤ (ν⁻¹ - ‖x - z_star‖) / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        (by field_simp [show ‖z_star‖ + 1 ≠ 0 by positivity])
    have hsmul : ‖η_z • z_star‖ < ν⁻¹ - ‖x - z_star‖ := by
      rw [norm_smul, Real.norm_of_nonneg hη_pos.le]; nlinarith [hη_pos, sub_pos.mpr hx_dist]
    linarith [norm_add_le (x - z_star) (η_z • z_star)]
  set margin : ℝ := min (η_z * s) (Real.sqrt 2 * δ)
  have hmargin_pos : 0 < margin := lt_min (by positivity) (by positivity)
  set δ₂ : ℝ := min (δ / 4) (margin / (4 * Real.sqrt 2))
  have hδ₂_pos : 0 < δ₂ := lt_min (by positivity) (by positivity)
  set δ₁ : ℝ := δ₂ / 2; have hδ₁_pos : 0 < δ₁ := by positivity
  have hmargin_2δ₂ : Real.sqrt 2 * (δ₂ + 2 * δ₁) ≤ margin := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 4 * Real.sqrt 2)).mp
      (min_le_right (δ / 4) (margin / (4 * Real.sqrt 2)))
    have h2 : Real.sqrt 2 * (δ₂ + 2 * δ₁) = 2 * Real.sqrt 2 * δ₂ := by dsimp only [δ₁]; ring
    linarith
  obtain ⟨ε_pmds, hε_pmds, hpmds⟩ := paul_pmds_one_step hν hδ₂_pos
  set rate : ℝ := ν ^ 2 * δ₂ / (2 * (1 + ν * δ₂)); have hrate_pos : 0 < rate := by positivity
  set d : ℝ := ‖zHat - z₀‖; set τ : ℝ := (d + 1) / rate; have ha : (-1 : ℝ) < 0 := by norm_num
  have hSD_u : squareDiamond R ≠ Set.univ := squareDiamond_ne_univ R
  have hD0_u : D0 ≠ Set.univ := fun hu ↦ hSD_u (eq_univ_of_univ_subset (hu ▸ hD0_sub))
  obtain ⟨hloc_ψ, hloc_u0⟩ := plateau_local_bounds (R := R) D0
  refine ⟨τ, by positivity, δ₁, hδ₁_pos, ε_pmds, hε_pmds, fun t ht ε hε ↦ ?_⟩
  set N : ℕ := numRounds t ε
  let α : ℕ → ℝ := fun n ↦ if d = 0 then 0 else min 1 (rate * (n : ℝ) * ε ^ 2 / d)
  let z : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ (1 - α n) • z₀ + α n • zHat
  have hα_bd : ∀ n, 0 ≤ α n ∧ α n ≤ 1 := fun n ↦ by
    dsimp only [α]; split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
  have hz_step : ∀ n : ℕ, ‖z (n + 1) - z n‖ ≤ rate * ε ^ 2 := fun n ↦ by
    rw [show z (n + 1) - z n = (α (n + 1) - α n) • (zHat - z₀) by dsimp only [z]; module,
      norm_smul, Real.norm_eq_abs]
    dsimp only [α]; split_ifs with hd0
    · simp only [sub_self, abs_zero, zero_mul]; positivity
    · have hd_pos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
      have hinc : rate * (n : ℝ) * ε ^ 2 / d ≤ rate * ((n + 1 : ℕ) : ℝ) * ε ^ 2 / d :=
        div_le_div_of_nonneg_right (by
          have : rate * ((n + 1 : ℕ) : ℝ) * ε ^ 2 - rate * (n : ℝ) * ε ^ 2 = rate * ε ^ 2 := by
            push_cast; ring
          linarith [show 0 ≤ rate * ε ^ 2 by positivity]) hd_pos.le
      have hdiff_le : min 1 (rate * ((n + 1 : ℕ) : ℝ) * ε ^ 2 / d) -
          min 1 (rate * (n : ℝ) * ε ^ 2 / d) ≤ rate * ε ^ 2 / d := by
        rcases le_total 1 (rate * (n : ℝ) * ε ^ 2 / d) with h1 | h1
        · rw [min_eq_left h1, min_eq_left (h1.trans hinc), sub_self]; positivity
        · rw [min_eq_right h1]
          linarith [min_le_right (1 : ℝ) (rate * ((n + 1 : ℕ) : ℝ) * ε ^ 2 / d),
            show rate * ((n + 1 : ℕ) : ℝ) * ε ^ 2 / d - rate * (n : ℝ) * ε ^ 2 / d =
              rate * ε ^ 2 / d by push_cast; ring]
      rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min_left 1 hinc))]
      exact (mul_le_mul_of_nonneg_right hdiff_le (norm_nonneg _)).trans_eq (div_mul_cancel₀ _ hd0)
  have hz_l1 : ∀ n : ℕ, |(z n) 0| + |(z n) 1| ≤ s - margin := fun n ↦ by
    obtain ⟨hα0, hα1⟩ := hα_bd n
    have h_z0 : |z₀ 0| + |z₀ 1| ≤ s - margin := by
      linarith [min_le_left (η_z * s) (Real.sqrt 2 * δ)]
    have h_zh : |zHat 0| + |zHat 1| ≤ s - margin := by
      linarith [min_le_right (η_z * s) (Real.sqrt 2 * δ)]
    have h0 : |(z n) 0| ≤ (1 - α n) * |z₀ 0| + α n * |zHat 0| := by
      simpa [z, PiLp.add_apply, PiLp.smul_apply, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1),
        abs_of_nonneg hα0] using abs_add_le ((1 - α n) * z₀ 0) (α n * zHat 0)
    have h1 : |(z n) 1| ≤ (1 - α n) * |z₀ 1| + α n * |zHat 1| := by
      simpa [z, PiLp.add_apply, PiLp.smul_apply, abs_mul, abs_of_nonneg (sub_nonneg.mpr hα1),
        abs_of_nonneg hα0] using abs_add_le ((1 - α n) * z₀ 1) (α n * zHat 1)
    nlinarith
  have hz_ψp : ∀ n : ℕ, ∀ y ∈ Metric.closedBall (z n) (ν⁻¹ + δ₂),
      δ₁ ≤ signedDistPlateau (-1) (squareDiamond R) y := fun n y hy ↦ by
    have hball_z : Metric.ball (z n) (ν⁻¹ + δ₂ + 2 * δ₁) ⊆ squareDiamond R :=
      (ball_subset_squareDiamond_iff (by positivity)).mpr
        (by have h1 := hz_l1 n; dsimp only [s] at h1; linarith)
    exact (lt_signedDistPlateau_of_ball_subset ha hδ₁_pos (r := 2 * δ₁) (by linarith) hSD_u
      fun w hw ↦ hball_z (Metric.mem_ball.mpr (by
        linarith [dist_triangle w y (z n), Metric.mem_ball.mp hw,
          Metric.mem_closedBall.mp hy]))).le
  have hz_N : z N = zHat := by
    have hN_ge : d ≤ rate * (N : ℝ) * ε ^ 2 := by
      have h2 := le_numRounds_mul_sq (t := t) hε.1
      have h3 : d + 1 = rate * τ := by dsimp only [τ]; field_simp [hrate_pos.ne']
      nlinarith
    dsimp only [z, α]; split_ifs with hd0
    · rw [show zHat = z₀ from sub_eq_zero.mp (norm_eq_zero.mp hd0)]; simp
    · rw [min_eq_left ((one_le_div (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0))).mpr hN_ge)]
      simp
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k ↦ Metric.closedBall (z (N - k)) (ν⁻¹ + δ₂)
  have hS0 : ∀ y ∈ S 0, δ₁ ≤ signedDistPlateau (-1) D0 y := fun y hy ↦ by
    simp only [S, Nat.sub_zero, hz_N] at hy
    have h2δ₂_lt : δ₂ + 2 * δ₁ < δ := by
      dsimp only [δ₁]; linarith [min_le_left (δ / 4) (margin / (4 * Real.sqrt 2))]
    exact (lt_signedDistPlateau_of_ball_subset ha hδ₁_pos (r := 2 * δ₁) (by linarith) hD0_u
      fun w hw ↦ hball_D0 (Metric.mem_ball.mpr (by
        linarith [dist_triangle w y zHat, Metric.mem_ball.mp hw,
          Metric.mem_closedBall.mp hy]))).le
  have hS_step : ∀ k : ℕ, ∀ y ∈ S (k + 1), δ₁ ≤ signedDistPlateau (-1) ∅ y ∨
      (δ₁ ≤ signedDistPlateau (-1) (squareDiamond R) y ∧
        ∃ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 2)),
          Orthonormal ℝ v ∧ ‖w‖ = 1 ∧ ∀ b : Fin 1 → Bool, y + playerStep ε ν v w b ∈ S k) := by
    intro k y hy; refine Or.inr ⟨hz_ψp (N - (k + 1)) y hy, ?_⟩
    obtain ⟨v, w, hvw⟩ := exists_isPaulConcentric (by decide) y (z (N - (k + 1)))
    have hvw_d := (isPaulConcentric_def y (z (N - (k + 1))) v w).mp hvw
    refine ⟨v, w, hvw_d.1, hvw_d.2.1, fun b ↦ hpmds ε hε y (z (N - (k + 1))) (z (N - k)) v w b
      hvw ?_ hy⟩
    rcases le_or_gt (k + 1) N with hkN | hkN
    · rw [show N - k = N - (k + 1) + 1 by omega]; exact hz_step _
    · rw [show N - (k + 1) = 0 by omega, show N - k = 0 by omega, sub_self, norm_zero]; positivity
  rw [gameValue_def]
  exact le_gameValueRounds_of_paul_invariant hν.le (by decide) hloc_ψ hloc_u0 hε.1.le S hS0
    hS_step N x (by
      have hα0 : α 0 = 0 := by simp [α]
      simpa [S, z, hα0, Metric.mem_closedBall, dist_eq_norm] using
        (by linarith : ‖x - z₀‖ ≤ ν⁻¹ + δ₂))

/-! ### Full Asymptotic Evolution Theorem (`prop_squareBoxes`) -/

private lemma plateau_diamond_setup {R : ℝ} {D0 : Set (EuclideanSpace ℝ (Fin 2))}
    (hD0_sub : D0 ⊆ squareDiamond R) :
    let ψMinus := signedDistPlateau (-1) (∅ : Set (EuclideanSpace ℝ (Fin 2)))
    let ψPlus := signedDistPlateau (-1) (squareDiamond R)
    let u0 := signedDistPlateau (-1) D0
    LipschitzWith 2 ψMinus ∧ LipschitzWith 2 ψPlus ∧ Continuous u0 ∧ InitialPlateau (-1) u0 ∧
      (∀ y, ψMinus y ≤ u0 y ∧ u0 y ≤ ψPlus y) ∧
      (∃ R₀ > 0, ∀ y, y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ →
        ψMinus y ≤ -1 ∧ -1 ≤ ψPlus y) ∧
      (∅ : Set (EuclideanSpace ℝ (Fin 2))) = {y | 0 ≤ ψMinus y} := by
  have ha : (-1 : ℝ) < 0 := by norm_num
  have hSD_u : squareDiamond R ≠ Set.univ := squareDiamond_ne_univ R
  have hD0_u : D0 ≠ Set.univ := fun hu ↦ hSD_u (eq_univ_of_univ_subset (hu ▸ hD0_sub))
  exact ⟨lipschitzWith_signedDistPlateau (-1) ∅,
    lipschitzWith_signedDistPlateau (-1) (squareDiamond R), continuous_signedDistPlateau (-1) D0,
    initialPlateau_signedDistPlateau ha ((isBounded_squareDiamond R).subset hD0_sub),
    fun y ↦ ⟨signedDistPlateau_mono ha (empty_subset D0) hD0_u y,
      signedDistPlateau_mono ha hD0_sub hSD_u y⟩,
    ⟨1, one_pos, fun y _ ↦ ⟨by simp, le_signedDistPlateau ha (squareDiamond R) y⟩⟩,
    (closure_empty (X := EuclideanSpace ℝ (Fin 2))).symm.trans
      (setOf_nonneg_signedDistPlateau ha isOpen_empty).symm⟩

/-- Asymptotic convergence of the open and closed evolutions `D` and `E` of the upper-obstacle
mean curvature flow with driving force `0 < ν` inside the rotated square box `squareDiamond R`:
under any of the three radius regimes (`R = √2 ν⁻¹` with `Metric.ball 0 ν⁻¹ ⊆ D0`, `R < √2 ν⁻¹`,
or `√2 ν⁻¹ < R` with `Metric.ball zHat (ν⁻¹ + δ) ⊆ D0` for some `zHat` and `δ > 0`), both `D_t`
and `E_t` satisfy `A ⊆ liminfSets · ⊆ limsupSets · ⊆ closure A` for
`A = squareBoxesAsymptotic ν (squareDiamond R)`. -/
theorem prop_squareBoxes {ν R : ℝ} (hν : 0 < ν) (hR : 0 < R)
    {D0 : Set (EuclideanSpace ℝ (Fin 2))} (hD0_open : IsOpen D0)
    (hD0_sub : D0 ⊆ squareDiamond R)
    {D E : ℝ → Set (EuclideanSpace ℝ (Fin 2))}
    (hD : IsOpenEvolution ν D0 ∅ (squareDiamond R) D)
    (hE : IsClosedEvolution ν (closure D0) ∅ (closure (squareDiamond R)) E)
    (hcases : (R = Real.sqrt 2 * ν⁻¹ ∧ Metric.ball 0 ν⁻¹ ⊆ D0) ∨
      R < Real.sqrt 2 * ν⁻¹ ∨
      (Real.sqrt 2 * ν⁻¹ < R ∧
        ∃ zHat : EuclideanSpace ℝ (Fin 2), ∃ δ > 0, Metric.ball zHat (ν⁻¹ + δ) ⊆ D0)) :
    let A := squareBoxesAsymptotic ν (squareDiamond R)
    (A ⊆ liminfSets D ∧ liminfSets D ⊆ limsupSets D ∧ limsupSets D ⊆ closure A) ∧
      (A ⊆ liminfSets E ∧ liminfSets E ⊆ limsupSets E ∧ limsupSets E ⊆ closure A) := by
  intro A
  have hDE :=
    isOpenEvolution_subset_isClosedEvolution hD hE subset_closure Subset.rfl subset_closure
  have ha : (-1 : ℝ) < 0 := by norm_num
  set ψMinus := signedDistPlateau (-1) (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  set ψPlus := signedDistPlateau (-1) (squareDiamond R)
  set u0 := signedDistPlateau (-1) D0
  obtain ⟨hL_m, hL_p, hu0_c, hu0_p, hcompat, hobs_ext, hempty_eq⟩ :=
    plateau_diamond_setup hD0_sub
  have h_lower : A ⊆ liminfSets D := by
    rcases hcases with ⟨hR_eq, hball_sub⟩ | hR_lt | ⟨hR_gt, zHat, δ, hδ, hball_D0⟩
    · intro x hxA
      have hx_ball : x ∈ Metric.ball 0 ν⁻¹ := (squareBoxesAsymptotic_eq_ball_of_eq hν hR_eq) ▸ hxA
      rw [liminfSets_def]; simp only [mem_iUnion, mem_iInter]; refine ⟨1, one_pos, fun t ht ↦ ?_⟩
      obtain ⟨c, εSeq, hc, hε_pos, hε_lim, hge⟩ :=
        squareBoxes_paul_ball_seq_bound hν hR_eq hball_sub hD0_sub hx_ball (one_pos.trans ht)
      exact mem_openEvolution_of_seq_gameValue_ge (d := 2) (by decide) ν ⟨2, hL_m⟩ ⟨2, hL_p⟩
        hu0_c hu0_p hcompat hobs_ext (setOf_pos_signedDistPlateau ha hD0_open).symm
        (setOf_pos_signedDistPlateau ha isOpen_empty).symm
        (setOf_pos_signedDistPlateau ha (isOpen_squareDiamond R)).symm
        hD (one_pos.trans ht).le hc hε_pos hε_lim hge
    · rw [show A = ∅ from squareBoxesAsymptotic_eq_empty_of_lt hν hR_lt]; exact empty_subset _
    · intro x hxA
      obtain ⟨τ, hτ, c, hc, ε₀, hε₀, hgame⟩ :=
        squareBoxes_paul_large_bound hν hR_gt hδ hball_D0 hD0_sub hxA
      rw [liminfSets_def]; simp only [mem_iUnion, mem_iInter]
      exact ⟨τ, hτ, fun t ht ↦ mem_openEvolution_of_eventually_gameValue_ge (d := 2) (by decide) ν
        ⟨2, hL_m⟩ ⟨2, hL_p⟩ hu0_c hu0_p hcompat hobs_ext
        (setOf_pos_signedDistPlateau ha hD0_open).symm
        (setOf_pos_signedDistPlateau ha isOpen_empty).symm
        (setOf_pos_signedDistPlateau ha (isOpen_squareDiamond R)).symm hD (hτ.trans ht).le hc
        (Filter.mem_of_superset (Ioo_mem_nhdsGT hε₀) fun ε hε ↦ hgame t ht ε hε)⟩
  have h_upper : limsupSets E ⊆ closure A := by
    intro x hx_ls; by_contra hx_not_clA
    have hx_cl_SD : x ∈ closure (squareDiamond R) := by
      rw [limsupSets_def] at hx_ls; simp only [mem_iInter, mem_iUnion] at hx_ls
      obtain ⟨t, ht, hxt⟩ := hx_ls 1 one_pos
      exact (hE.subset_obstacles (one_pos.trans ht).le).2 hxt
    have hx_l1 : |x 0| + |x 1| ≤ R := by rwa [closure_squareDiamond_eq hR] at hx_cl_SD
    have hE_excl : (∃ τ > 0, ∃ c > 0, ∃ ε₀ > 0, ∀ t > τ, ∀ ε ∈ Ioo 0 ε₀,
        gameValue ν ψMinus ψPlus u0 0 x t ε ≤ -c) → False := by
      rintro ⟨τ, hτ, c, hc, ε₀, hε₀, hgame⟩
      rw [limsupSets_def] at hx_ls; simp only [mem_iInter, mem_iUnion] at hx_ls
      obtain ⟨t, ht, hxt⟩ := hx_ls τ hτ
      exact notMem_closedEvolution_of_eventually_gameValue_le (d := 2) (by decide) ν ⟨2, hL_m⟩
        ⟨2, hL_p⟩ hu0_c hu0_p hcompat hobs_ext (setOf_nonneg_signedDistPlateau ha hD0_open).symm
        hempty_eq (setOf_nonneg_signedDistPlateau ha (isOpen_squareDiamond R)).symm hE
        (hτ.trans ht).le (neg_lt_zero.mpr hc)
        (Filter.mem_of_superset (Ioo_mem_nhdsGT hε₀) fun ε hε ↦ hgame t ht ε hε) hxt
    rcases hcases with ⟨hR_eq, _⟩ | hR_lt | ⟨hR_gt, _⟩
    · exact hE_excl (squareBoxes_carol_corner_bound hν hR_eq.ge u0 hx_l1 hx_not_clA)
    · exact hE_excl (squareBoxes_carol_small_bound hν hR hR_lt u0 x)
    · exact hE_excl (squareBoxes_carol_corner_bound hν hR_gt.le u0 hx_l1 hx_not_clA)
  exact ⟨⟨h_lower, liminfSets_subset_limsupSets D,
      (limsupSets_mono fun t ht ↦ hDE t ht.le).trans h_upper⟩,
    ⟨h_lower.trans (liminfSets_mono fun t ht ↦ hDE t ht.le),
      liminfSets_subset_limsupSets E, h_upper⟩⟩

end Papers.arxiv_2403_00358
